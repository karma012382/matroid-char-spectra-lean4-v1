import LiftP.Kinds
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000
namespace LiftP

def cA50 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [2, 4, 7], [2, 5, 8], [2, 6, 9], [3, 4, 8], [3, 5, 9], [7, 8, 9]]⟩
def kA50 : Kind := .sing
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .par 3 0 1 6, .int 8 2 5 3 4 6 true, .int 9 2 6 3 5 8 true]⟩
    us := [⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 0 1 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 0, 0]), .tri 0 6 9, (decP [1, 0, 0, 0])⟩, ⟨(decP [2, 1, 0, 0, -1, 0, 0, 0]), .tri 0 6 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 2, 0, 0, 0]), .tri 1 8 9, (decP [1, 1, 0, 0, -1, 0, 0, 0])⟩]
    ts := [(9, 7, 8)]
    dops := [.dvs 0 (-1) [1] (decP [1, 1, 0, 0, -2, 0, 0, 0])]
    dfs := [[]]
    f := (decP [1, 1, 0, 0, -2, 0, 0, 0])
    fi := 1
    sb := false
    sr := 0
    ss := []
    si := 0
    qs := [(7, 8, 9, [], (decP [-1, 1, 0, 0, 1, 0, 0, 0]))]
    alts := [([.dvs 1 1 [] (decP [1, 0, 0, 0])], [[]])] }
  ⟨7, ⟨2, 0, 0⟩, 0, 1⟩ .good .good .good .good
theorem okA50 : kindOK cA50 kA50 = true := by decide +kernel

def cA51 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [2, 4, 7], [2, 5, 8], [2, 6, 9], [3, 5, 9], [3, 6, 8], [4, 8, 9]]⟩
def kA51 : Kind := .emp
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .par 3 0 1 6, .int 8 2 5 3 6 5 true, .int 9 2 6 3 5 8 true]⟩
    us := [⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 0 1 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 0, 0]), .tri 0 4 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 3, 0, 0, 0]), .tri 1 8 9, (decP [1, 1, 0, 0, -1, 0, 0, 0])⟩, ⟨(decP [3, 1, 0, 0, 1, 0, 0, 0]), .tri 0 8 9, (decP [-1, 1, 0, 0, 1, 0, 0, 0])⟩]
    ts := [(9, 4, 8)]
    ops := [.dvs 0 1 [1, 1] (decP [1, 0, 0, 0])]
    fss := [[]] }
theorem okA51 : kindOK cA51 kA51 = true := by decide +kernel

def cA52 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [2, 4, 7], [2, 5, 8], [3, 4, 9], [3, 6, 8], [5, 6, 9], [7, 8, 9]]⟩
def kA52 : Kind := .sing
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .par 3 0 1 6, .int 8 2 5 3 6 5 true, .int 9 3 4 5 6 8 true]⟩
    us := [⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 0 1 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 0, 0]), .tri 0 1 9, (decP [-1, 0, 0, 0])⟩, ⟨(decP [3, 1, 0, 0, 1, 0, 0, 0]), .tri 1 8 9, (decP [1, 0, 0, 0])⟩, ⟨(decP [2, 2, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0]), .tri 0 8 9, (decP [-1, 0, 0, 0])⟩]
    ts := [(9, 7, 8)]
    dops := [.dvs 0 (-1) [1] (decP [2, 1, 0, 0, 1, 0, 0, 0])]
    dfs := [[]]
    f := (decP [2, 1, 0, 0, 1, 0, 0, 0])
    fi := 1
    sb := false
    sr := 0
    ss := []
    si := 0
    qs := [(7, 8, 9, [], (decP [-1, 1, 0, 0, 1, 0, 0, 0]))]
    alts := [([.dvs 1 2 [] (decP [1, 0, 0, 0])], [[2]])] }
  ⟨7, ⟨3, 0, 0⟩, 0, 4⟩ .good .good .good .good
theorem okA52 : kindOK cA52 kA52 = true := by decide +kernel

def cA53 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [2, 4, 7, 8], [2, 5, 9], [3, 4, 9], [3, 5, 8], [6, 8, 9]]⟩
def kA53 : Kind := .sing
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .par 3 0 1 6, .int 8 2 4 3 5 6 true, .int 9 2 5 3 4 8 true]⟩
    us := [⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 0 1 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 0, 0]), .tri 1 8 9, (decP [-1, 1, 0, 0, 1, 0, 0, 0])⟩, ⟨(decP [2, 1, 0, 0, -1, 0, 0, 0]), .tri 0 6 9, (decP [-1, 0, 0, 0])⟩]
    ts := [(9, 6, 8)]
    dops := [.dvs 0 (-1) [1] (decP [2, 1, 0, 0, 1, 0, 0, 0])]
    dfs := [[]]
    f := (decP [2, 1, 0, 0, 1, 0, 0, 0])
    fi := 1
    sb := false
    sr := 0
    ss := []
    si := 0
    qs := [(6, 8, 9, [], (decP [-1, 1, 0, 0, 1, 0, 0, 0]))]
    alts := [([.dvs 1 2 [] (decP [1, 0, 0, 0])], [[2]])] }
  ⟨7, ⟨3, 0, 0⟩, 0, 4⟩ .good .good .good .good
theorem okA53 : kindOK cA53 kA53 = true := by decide +kernel

def cA54 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [2, 4, 8], [2, 5, 9], [3, 4, 9], [3, 6, 8], [7, 8, 9]]⟩
def kA54 : Kind := .sing
  { ch := ⟨0, 1, 4, 7, [.int 5 0 4 1 7 4 true, .int 6 0 7 1 4 5 true, .par 2 0 1 6, .par 3 0 1 6, .int 8 2 4 3 6 2 true, .int 9 2 5 3 4 8 true]⟩
    us := [⟨(decP [1, 0, 1, 0]), .par 1, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 0, 1, 0, -1, 0, 0, 0]), .tri 0 8 9, (decP [-1, 2, 0, 0, 1, 1, 1, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 1 8 9, (decP [1, 1, 0, 0, -1, 0, 1, 0])⟩, ⟨(decP [1, 0, 1, 0, 1, 0, 0, 0]), .tri 3 5 6, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 0, 0]), .tri 2 5 6, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 1, 0]), .tri 0 1 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 1, 0, -1, 0, 0, 0]), .tri 1 5 8, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 1, 0, -1, 1, 0, 0, 1, 0, 1, 0]), .tri 0 6 9, (decP [1, 0, 0, 0])⟩]
    ts := [(9, 7, 8)]
    dops := [.dvs 0 (-1) [6] (decP [1, 1, 1, 0, -1, 1, 0, 0, 1, 0, 0, 0])]
    dfs := [[]]
    f := (decP [1, 1, 1, 0, -1, 1, 0, 0, 1, 0, 0, 0])
    fi := 1
    sb := false
    sr := 0
    ss := []
    si := 0
    qs := [(7, 8, 9, [], (decP [-1, 1, 0, 0, 1, 0, 1, 0]))]
    alts := [([.dvs 1 1 [2] (decP [1, 0, 0, 0])], [[]])] }
  ⟨7, ⟨2, 4, 0⟩, 0, 5⟩ .good .good .good .good
theorem okA54 : kindOK cA54 kA54 = true := by decide +kernel

def cA55 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [2, 4, 8], [2, 5, 9], [3, 4, 9], [3, 7, 8], [6, 8, 9]]⟩
def kA55 : Kind := .sing
  { ch := ⟨0, 1, 4, 7, [.int 5 0 4 1 7 4 true, .int 6 0 7 1 4 5 true, .par 2 0 1 6, .par 3 0 1 6, .int 8 2 4 3 7 2 true, .int 9 2 5 3 4 8 true]⟩
    us := [⟨(decP [1, 0, 1, 0]), .par 1, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 0, 1, 0, -1, 0, 0, 0]), .tri 0 4 8, (decP [-1, 1, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 0 6 8, (decP [-1, 0, 1, 0])⟩, ⟨(decP [1, 0, 1, 0, 1, 0, 0, 0]), .tri 3 5 6, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 0, 0]), .tri 2 5 6, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 1, 0]), .tri 0 1 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 1, 0, -1, 0, 0, 0]), .tri 5 6 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 1, 0, -1, 1, 0, 0, 1, 0, 1, 0]), .tri 0 6 9, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 1, 0, -1, 0, 0, 0]), .tri 1 8 9, (decP [1, 1, 0, 0, -1, 0, 1, 0])⟩, ⟨(decP [2, 0, 1, 0, -1, 0, 0, 0]), .tri 0 8 9, (decP [-1, 2, 0, 0, 1, 1, 1, 0])⟩]
    ts := [(9, 6, 8)]
    dops := [.dvs 0 1 [6] (decP [1, 1, 1, 0, 1, 0, 1, 0, -1, 0, 0, 0])]
    dfs := [[]]
    f := (decP [1, 1, 1, 0, 1, 0, 1, 0, -1, 0, 0, 0])
    fi := 1
    sb := false
    sr := 0
    ss := []
    si := 0
    qs := [(6, 8, 9, [], (decP [1, 1, 0, 0, -1, 0, 1, 0]))]
    alts := [([.dvs 1 1 [0] (decP [1, 0, 0, 0])], [[]])] }
  ⟨7, ⟨2, 5, 0⟩, 0, 3⟩ .good .good .good .good
theorem okA55 : kindOK cA55 kA55 = true := by decide +kernel

def cA56 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [2, 4, 8], [2, 5, 9], [3, 6, 9], [3, 7, 8], [4, 7, 9], [5, 6, 8]]⟩
def kA56 : Kind := .free ⟨0, 1, 4, 7, [.int 5 0 4 1 7 4 true, .int 6 0 7 1 4 5 true, .par 2 0 1 6, .int 8 2 4 5 6 2 true, .int 3 0 1 7 8 2 true, .int 9 2 5 3 6 8 true]⟩ 7 ⟨2, 0, 0⟩
theorem okA56 : kindOK cA56 kA56 = true := by decide +kernel

def cA57 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [2, 4, 8], [2, 7, 9], [3, 4, 9], [3, 7, 8], [5, 6, 8, 9]]⟩
def kA57 : Kind := .free ⟨0, 1, 4, 7, [.int 5 0 4 1 7 4 true, .int 6 0 7 1 4 5 true, .par 2 0 1 6, .int 8 2 4 5 6 2 true, .int 3 0 1 7 8 2 true, .int 9 2 7 3 4 8 true]⟩ 7 ⟨2, 0, 0⟩
theorem okA57 : kindOK cA57 kA57 = true := by decide +kernel

def cA58 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7, 8], [2, 4, 7], [2, 5, 6, 9], [3, 6, 8], [3, 7, 9], [4, 8, 9]]⟩
def kA58 : Kind := .emp
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .par 3 0 1 6, .int 8 1 5 3 6 5 true, .int 9 2 5 3 7 8 true]⟩
    us := [⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 0 1 9, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 0, 0]), .tri 0 4 8, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -2, 0, 0, 0]), .tri 1 4 9, (decP [-1, 0, 0, 0])⟩]
    ts := [(6, 2, 5)]
    ops := [.dvs 0 2 [] (decP [1, 0, 0, 0])]
    fss := [[2]] }
theorem okA58 : kindOK cA58 kA58 = true := by decide +kernel

def cA59 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7, 8], [2, 4, 7], [2, 5, 9], [3, 4, 8], [3, 5, 6], [3, 7, 9], [6, 8, 9]]⟩
def kA59 : Kind := .emp
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .int 3 0 1 5 6 2 true, .int 8 1 5 3 4 6 true, .int 9 2 5 3 7 8 true]⟩
    us := []
    ts := [(9, 6, 8)]
    ops := [.dvs 0 (-5) [] (decP [1, 0, 0, 0])]
    fss := [[5]] }
theorem okA59 : kindOK cA59 kA59 = true := by decide +kernel

end LiftP
