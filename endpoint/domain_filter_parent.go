/*
Copyright 2017 The Kubernetes Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
*/

package endpoint

import (
	"regexp"
	"regexp/syntax"
	"sort"
	"strconv"
	"strings"
	"unicode"
)

func regexFilterConfigured(regex, regexExclusion *regexp.Regexp) bool {
	return (regex != nil && regex.String() != "") || (regexExclusion != nil && regexExclusion.String() != "")
}

// matchRegexParent accepts a parent only when some proper subdomain could pass Match:
// it matches the inclusion regex, if set, and does not match the exclusion regex.
// Whether the parent name itself is excluded does not decide the result.
func matchRegexParent(regex, regexExclusion *regexp.Regexp, domain string) bool {
	parent := normalizeDomain(domain)
	if parent == "" {
		return false
	}
	return regexAllowsProperSubdomain(regexPattern(regex), regexPattern(regexExclusion), parent)
}

func regexPattern(re *regexp.Regexp) string {
	if re == nil {
		return ""
	}
	return re.String()
}

// regexAllowsProperSubdomain searches for a normalized name that ends with
// "."+parent and would be accepted by Match. It walks the regex NFAs rather
// than listing names. The alphabet includes DNS label characters and every rune
// in a small character-class range, so a class is not reduced to one sample
// that an exclusion might remove.
func regexAllowsProperSubdomain(include, exclude, parent string) bool {
	includeProg, ok := compileOptionalProg(include)
	if !ok {
		return false
	}
	excludeProg, ok := compileOptionalProg(exclude)
	if !ok {
		return false
	}

	suffix := []rune("." + parent)
	runes := searchAlphabet(includeProg, excludeProg, suffix)
	start := parentSearchState{atBegin: true}
	if includeProg != nil {
		start.incAtBegin = true
	}
	if excludeProg != nil {
		start.excl = nfaKey(startNFA(excludeProg))
	}

	seen := map[parentSearchState]struct{}{}
	queue := []parentSearchState{start}
	for len(queue) > 0 {
		st := queue[0]
		queue = queue[1:]
		if _, exists := seen[st]; exists {
			continue
		}
		seen[st] = struct{}{}

		if excludeProg != nil && nfaMatch(excludeProg, parseNFAKey(st.excl), st.atBegin, false) {
			continue
		}
		if st.suf == len(suffix) && candidateAccepted(includeProg, excludeProg, st) {
			return true
		}

		for _, next := range nextParentSearchStates(includeProg, excludeProg, st, suffix, runes) {
			if _, exists := seen[next]; !exists {
				queue = append(queue, next)
			}
		}
	}
	return false
}

type parentSearchState struct {
	incPC      uint32
	incStarted bool
	incMatched bool
	incAtBegin bool
	excl       string
	suf        int
	atBegin    bool
}

func candidateAccepted(includeProg, excludeProg *syntax.Prog, st parentSearchState) bool {
	if includeProg != nil && !inclusionMatchesAtEnd(includeProg, st) {
		return false
	}
	if excludeProg != nil && nfaMatch(excludeProg, parseNFAKey(st.excl), st.atBegin, true) {
		return false
	}
	return true
}

func inclusionMatchesAtEnd(prog *syntax.Prog, st parentSearchState) bool {
	if st.incMatched {
		return true
	}
	pc := st.incPC
	if !st.incStarted {
		pc = uint32(prog.Start)
	}
	return reachesRegexMatch(prog, pc, st.incAtBegin, true)
}

func nextParentSearchStates(includeProg, excludeProg *syntax.Prog, st parentSearchState, suffix, runes []rune) []parentSearchState {
	if includeProg == nil {
		return consumeAll(excludeProg, st, suffix, runes, true)
	}

	var out []parentSearchState
	_, midMatch := inclusionMatchFlags(includeProg, st)
	if st.incMatched || midMatch {
		out = append(out, consumeAll(excludeProg, st, suffix, runes, true)...)
	}
	if !st.incStarted {
		started := st
		started.incPC = uint32(includeProg.Start)
		started.incStarted = true
		started.incAtBegin = st.atBegin
		out = append(out, started)
		out = append(out, consumeAll(excludeProg, st, suffix, runes, st.incMatched)...)
		return out
	}
	for _, step := range inclusionRuneSteps(includeProg, st, runes) {
		next := advanceConsumed(excludeProg, st, suffix, step.r, step.matched)
		next.incPC = step.pc
		next.incStarted = true
		out = append(out, next)
	}
	return out
}

func consumeAll(excludeProg *syntax.Prog, st parentSearchState, suffix, runes []rune, matched bool) []parentSearchState {
	out := make([]parentSearchState, 0, len(runes))
	for _, r := range runes {
		out = append(out, advanceConsumed(excludeProg, st, suffix, r, matched))
	}
	return out
}

type runeStep struct {
	pc      uint32
	r       rune
	matched bool
}

func inclusionRuneSteps(prog *syntax.Prog, st parentSearchState, runes []rune) []runeStep {
	var out []runeStep
	seenPC := map[uint32]struct{}{}
	var walk func(pc uint32)
	walk = func(pc uint32) {
		if _, exists := seenPC[pc]; exists {
			return
		}
		seenPC[pc] = struct{}{}
		inst := prog.Inst[pc]
		switch inst.Op {
		case syntax.InstAlt, syntax.InstAltMatch:
			walk(inst.Out)
			walk(inst.Arg)
		case syntax.InstNop, syntax.InstCapture:
			walk(inst.Out)
		case syntax.InstEmptyWidth:
			if emptyWidthOK(syntax.EmptyOp(inst.Arg), st.incAtBegin, false) {
				walk(inst.Out)
			}
		case syntax.InstRune, syntax.InstRune1, syntax.InstRuneAny, syntax.InstRuneAnyNotNL:
			for _, r := range runes {
				if instConsumesRune(inst, r) {
					out = append(out, runeStep{pc: inst.Out, r: r, matched: st.incMatched})
				}
			}
		}
	}
	walk(st.incPC)
	return out
}

func advanceConsumed(excludeProg *syntax.Prog, st parentSearchState, suffix []rune, r rune, matched bool) parentSearchState {
	next := parentSearchState{
		incMatched: matched,
		suf:        nextSuffixState(suffix, st.suf, r),
	}
	if excludeProg != nil {
		next.excl = nfaKey(advanceNFA(excludeProg, parseNFAKey(st.excl), r))
	}
	return next
}

func inclusionMatchFlags(prog *syntax.Prog, st parentSearchState) (bool, bool) {
	if st.incMatched && !st.incStarted {
		return true, true
	}
	pc := st.incPC
	if !st.incStarted {
		pc = uint32(prog.Start)
	}
	endMatch := st.incMatched || reachesRegexMatch(prog, pc, st.incAtBegin, true)
	midMatch := st.incMatched || reachesRegexMatch(prog, pc, st.incAtBegin, false)
	return endMatch, midMatch
}

func compileOptionalProg(pattern string) (*syntax.Prog, bool) {
	if pattern == "" {
		return nil, true
	}
	return compileRegexProg(pattern)
}

func compileRegexProg(pattern string) (*syntax.Prog, bool) {
	parsed, err := syntax.Parse(pattern, syntax.Perl)
	if err != nil {
		return nil, false
	}
	prog, err := syntax.Compile(parsed.Simplify())
	if err != nil {
		return nil, false
	}
	return prog, true
}

func instConsumesRune(inst syntax.Inst, r rune) bool {
	switch inst.Op {
	case syntax.InstRune:
		return inst.MatchRune(r)
	case syntax.InstRune1:
		return len(inst.Rune) > 0 && r == inst.Rune[0]
	case syntax.InstRuneAny:
		return true
	case syntax.InstRuneAnyNotNL:
		return r != '\n'
	default:
		return false
	}
}

func reachesRegexMatch(prog *syntax.Prog, pc uint32, atBegin, atEnd bool) bool {
	for _, reached := range closeNFA(prog, []uint32{pc}, atBegin, atEnd) {
		if prog.Inst[reached].Op == syntax.InstMatch {
			return true
		}
	}
	return false
}

func emptyWidthPending(op syntax.EmptyOp, atBegin, atEnd bool) bool {
	if atEnd {
		return false
	}
	if op&(syntax.EmptyBeginText|syntax.EmptyBeginLine) != 0 && !atBegin {
		return false
	}
	return op&(syntax.EmptyEndText|syntax.EmptyEndLine) != 0
}

func emptyWidthOK(op syntax.EmptyOp, atBegin, atEnd bool) bool {
	if op&syntax.EmptyBeginText != 0 && !atBegin {
		return false
	}
	if op&syntax.EmptyBeginLine != 0 && !atBegin {
		return false
	}
	if op&syntax.EmptyEndText != 0 && !atEnd {
		return false
	}
	if op&syntax.EmptyEndLine != 0 && !atEnd {
		return false
	}
	return true
}

func startNFA(prog *syntax.Prog) []uint32 {
	return closeNFA(prog, []uint32{uint32(prog.Start)}, true, false)
}

func advanceNFA(prog *syntax.Prog, threads []uint32, r rune) []uint32 {
	seen := map[uint32]struct{}{}
	var next []uint32
	add := func(pc uint32) {
		if _, exists := seen[pc]; exists {
			return
		}
		seen[pc] = struct{}{}
		next = append(next, pc)
	}
	for _, pc := range closeNFA(prog, []uint32{uint32(prog.Start)}, false, false) {
		if instConsumesRune(prog.Inst[pc], r) {
			add(prog.Inst[pc].Out)
		}
	}
	for _, pc := range threads {
		if instConsumesRune(prog.Inst[pc], r) {
			add(prog.Inst[pc].Out)
		}
	}
	return closeNFA(prog, next, false, false)
}

func nfaMatch(prog *syntax.Prog, threads []uint32, atBegin, atEnd bool) bool {
	for _, pc := range closeNFA(prog, threads, atBegin, atEnd) {
		if prog.Inst[pc].Op == syntax.InstMatch {
			return true
		}
	}
	for _, pc := range closeNFA(prog, []uint32{uint32(prog.Start)}, atBegin, atEnd) {
		if prog.Inst[pc].Op == syntax.InstMatch {
			return true
		}
	}
	return false
}

func closeNFA(prog *syntax.Prog, pcs []uint32, atBegin, atEnd bool) []uint32 {
	var out []uint32
	seen := map[uint32]struct{}{}
	var walk func(pc uint32)
	walk = func(pc uint32) {
		if _, exists := seen[pc]; exists {
			return
		}
		seen[pc] = struct{}{}
		inst := prog.Inst[pc]
		switch inst.Op {
		case syntax.InstAlt, syntax.InstAltMatch:
			walk(inst.Out)
			walk(inst.Arg)
		case syntax.InstNop, syntax.InstCapture:
			walk(inst.Out)
		case syntax.InstEmptyWidth:
			if emptyWidthOK(syntax.EmptyOp(inst.Arg), atBegin, atEnd) {
				walk(inst.Out)
			} else if emptyWidthPending(syntax.EmptyOp(inst.Arg), atBegin, atEnd) {
				// Keep end anchors until the candidate string actually ends.
				out = append(out, pc)
			}
		default:
			out = append(out, pc)
		}
	}
	for _, pc := range pcs {
		walk(pc)
	}
	return out
}

func nfaKey(pcs []uint32) string {
	if len(pcs) == 0 {
		return ""
	}
	sorted := append([]uint32(nil), pcs...)
	sort.Slice(sorted, func(i, j int) bool { return sorted[i] < sorted[j] })
	parts := make([]string, len(sorted))
	for i, pc := range sorted {
		parts[i] = strconv.FormatUint(uint64(pc), 10)
	}
	return strings.Join(parts, ",")
}

func parseNFAKey(key string) []uint32 {
	if key == "" {
		return nil
	}
	parts := strings.Split(key, ",")
	out := make([]uint32, 0, len(parts))
	for _, part := range parts {
		n, err := strconv.ParseUint(part, 10, 32)
		if err != nil {
			continue
		}
		out = append(out, uint32(n))
	}
	return out
}

func searchAlphabet(includeProg, excludeProg *syntax.Prog, suffix []rune) []rune {
	alphabet := map[rune]struct{}{}
	add := func(r rune) { alphabet[unicode.ToLower(r)] = struct{}{} }
	for _, r := range suffix {
		add(r)
	}
	for r := rune('a'); r <= 'z'; r++ {
		add(r)
	}
	for r := rune('0'); r <= '9'; r++ {
		add(r)
	}
	add('-')
	add('.')
	addProgRunes(alphabet, includeProg)
	addProgRunes(alphabet, excludeProg)
	return candidateRunes(alphabet, otherRune(alphabet))
}

func addProgRunes(alphabet map[rune]struct{}, prog *syntax.Prog) {
	if prog == nil {
		return
	}
	for _, inst := range prog.Inst {
		addInstRunes(alphabet, inst)
	}
}

func addInstRunes(alphabet map[rune]struct{}, inst syntax.Inst) {
	add := func(r rune) { alphabet[unicode.ToLower(r)] = struct{}{} }
	switch inst.Op {
	case syntax.InstRune1:
		if len(inst.Rune) > 0 {
			add(inst.Rune[0])
		}
	case syntax.InstRune:
		if len(inst.Rune) == 1 {
			add(inst.Rune[0])
			if syntax.Flags(inst.Arg)&syntax.FoldCase != 0 {
				for folded := unicode.SimpleFold(inst.Rune[0]); folded != inst.Rune[0]; folded = unicode.SimpleFold(folded) {
					add(folded)
				}
			}
			return
		}
		for i := 0; i+1 < len(inst.Rune); i += 2 {
			lo, hi := inst.Rune[i], inst.Rune[i+1]
			if hi >= lo && hi-lo <= 256 {
				for r := lo; r <= hi; r++ {
					add(r)
				}
				continue
			}
			add(lo)
			add(hi)
		}
	}
}

func candidateRunes(alphabet map[rune]struct{}, other rune) []rune {
	out := make([]rune, 0, len(alphabet)+1)
	for r := range alphabet {
		out = append(out, r)
	}
	return append(out, other)
}

func otherRune(alphabet map[rune]struct{}) rune {
	for r := rune(0x100); r < 0x150; r++ {
		if _, exists := alphabet[r]; !exists {
			return r
		}
	}
	return 0x150
}

func nextSuffixState(suffix []rune, state int, r rune) int {
	matched := append([]rune{}, suffix[:state]...)
	matched = append(matched, r)
	limit := state + 1
	if limit > len(suffix) {
		limit = len(suffix)
	}
	for n := limit; n > 0; n-- {
		if len(matched) >= n && runesEqual(matched[len(matched)-n:], suffix[:n]) {
			return n
		}
	}
	return 0
}

func runesEqual(a, b []rune) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}
