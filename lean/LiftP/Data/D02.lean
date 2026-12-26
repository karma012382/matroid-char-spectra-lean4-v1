import LiftP.Kinds
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000
namespace LiftP

def cA20 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 4, 6], [1, 5, 8], [1, 7, 9], [2, 4, 7], [2, 5, 9], [2, 6, 8], [3, 4, 8], [3, 5, 7], [3, 6, 9]]⟩
def kA20 : Kind := .emp
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 6 0 7 1 4 2 true, .par 3 0 1 6, .int 5 0 4 3 7 6 true, .int 8 1 5 2 6 5 true, .int 9 0 8 1 7 8 true]⟩
    us := [⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 0 6 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [2, 1, 0, 0, -1, 0, 0, 0]), .tri 0 4 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [2, 2, 0, 0, -2, 1, 0, 0, 1, 0, 0, 0]), .tri 5 6 9, (decP [-1, 0, 0, 0])⟩]
    ts := [(9, 2, 5)]
    ops := [.dvs 0 2 [0, 1] (decP [1, 0, 0, 0])]
    fss := [[2]] }
theorem okA20 : kindOK cA20 kA20 = true := by decide +kernel

def cA21 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [0, 8, 9], [1, 4, 6], [1, 5, 8], [1, 7, 9], [2, 4, 7, 8], [2, 5, 6, 9], [3, 4, 9], [3, 5, 7], [3, 6, 8]]⟩
def kA21 : Kind := .emp
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 6 0 7 1 4 2 true, .int 5 0 4 2 6 7 true, .int 3 0 1 5 7 6 true, .int 8 1 5 2 4 3 true, .int 9 0 8 1 7 8 true]⟩
    us := []
    ts := [(8, 3, 6)]
    ops := [.dvs 0 (-3) [] (decP [1, 0, 0, 0])]
    fss := [[3]] }
theorem okA21 : kindOK cA21 kA21 = true := by decide +kernel

def cA22 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [1, 8, 9], [2, 4, 7], [2, 5, 8], [2, 6, 9], [3, 4, 8], [3, 5, 6], [3, 7, 9]]⟩
def kA22 : Kind := .free ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .int 3 0 1 5 6 2 true, .int 8 2 5 3 4 6 true, .int 9 1 8 2 6 8 true]⟩ 7 ⟨0, 0, 0⟩
theorem okA22 : kindOK cA22 kA22 = true := by decide +kernel

def cA23 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [1, 8, 9], [2, 4, 7], [2, 5, 8], [2, 6, 9], [3, 4, 8], [3, 5, 9]]⟩
def kA23 : Kind := .sing
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .par 3 0 1 6, .int 8 2 5 3 4 6 true, .int 9 1 8 2 6 8 true]⟩
    us := [⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 0 1 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 0, 0]), .tri 3 5 6, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -2, 0, 0, 0]), .tri 0 4 9, (decP [1, 0, 0, 0])⟩, ⟨(decP [2, 1, 0, 0, -1, 0, 0, 0]), .tri 0 6 8, (decP [-1, 0, 0, 0])⟩]
    ts := [(9, 3, 5)]
    dops := [.dvs 0 1 [1] (decP [1, 1, 0, 0, 2, 0, 0, 0])]
    dfs := [[]]
    f := (decP [1, 1, 0, 0, 2, 0, 0, 0])
    fi := 1
    sb := false
    sr := 0
    ss := []
    si := 0
    qs := [(3, 5, 9, [], (decP [1, 1, 0, 0, -1, 0, 0, 0]))]
    alts := [([.dvs 1 1 [] (decP [1, 0, 0, 0])], [[]])] }
  ⟨7, ⟨5, 0, 0⟩, 0, 1⟩ .good .good .good .good
theorem okA23 : kindOK cA23 kA23 = true := by decide +kernel

def cA24 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [1, 8, 9], [2, 4, 7], [2, 5, 8], [2, 6, 9], [3, 4, 8], [3, 7, 9]]⟩
def kA24 : Kind := .emp
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .par 3 0 1 6, .int 8 2 5 3 4 6 true, .int 9 1 8 2 6 8 true]⟩
    us := [⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 0 1 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 0, 0]), .tri 3 5 6, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -2, 0, 0, 0]), .tri 0 4 9, (decP [1, 0, 0, 0])⟩, ⟨(decP [2, 1, 0, 0, -1, 0, 0, 0]), .tri 0 6 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 2, 0, 0, 0]), .tri 3 5 9, (decP [1, 1, 0, 0, -1, 0, 0, 0])⟩]
    ts := [(9, 3, 7)]
    ops := [.dvs 0 1 [1, 2] (decP [1, 0, 0, 0])]
    fss := [[]] }
theorem okA24 : kindOK cA24 kA24 = true := by decide +kernel

def cA25 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [1, 8, 9], [2, 4, 7], [2, 5, 8], [2, 6, 9], [3, 4, 9], [3, 5, 6], [3, 7, 8]]⟩
def kA25 : Kind := .emp
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .int 3 0 1 5 6 2 true, .int 8 2 5 3 7 6 true, .int 9 1 8 2 6 8 true]⟩
    us := []
    ts := [(9, 3, 4)]
    ops := [.dvs 0 (-8) [] (decP [1, 0, 0, 0])]
    fss := [[2, 2, 2]] }
theorem okA25 : kindOK cA25 kA25 = true := by decide +kernel

def cA26 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [1, 8, 9], [2, 4, 7], [2, 5, 8], [2, 6, 9], [3, 4, 9], [3, 6, 8]]⟩
def kA26 : Kind := .emp
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .par 3 0 1 6, .int 8 2 5 3 6 5 true, .int 9 1 8 2 6 8 true]⟩
    us := [⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 0 1 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 0, 0]), .tri 0 4 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -3, 0, 0, 0]), .tri 0 4 9, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 2, 0, 0, 0]), .tri 3 7 9, (decP [1, 1, 0, 0, -1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 3, 0, 0, 0]), .tri 3 5 9, (decP [1, 1, 0, 0, -1, 0, 0, 0])⟩]
    ts := [(9, 3, 4)]
    ops := [.dvs 0 3 [1] (decP [1, 0, 0, 0])]
    fss := [[3]] }
theorem okA26 : kindOK cA26 kA26 = true := by decide +kernel

def cA27 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [1, 8, 9], [2, 4, 7], [2, 5, 8], [2, 6, 9], [3, 4, 9], [3, 7, 8]]⟩
def kA27 : Kind := .sing
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .par 3 0 1 6, .int 8 2 5 3 7 6 true, .int 9 1 8 2 6 8 true]⟩
    us := [⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 0 1 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 0, 0]), .tri 3 5 6, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -2, 0, 0, 0]), .tri 0 6 9, (decP [1, 0, 0, 0])⟩, ⟨(decP [2, 1, 0, 0, -3, 0, 0, 0]), .tri 0 4 9, (decP [1, 0, 0, 0])⟩]
    ts := [(9, 3, 4)]
    dops := [.dvs 0 (-1) [1] (decP [1, 1, 0, 0, -3, 0, 0, 0])]
    dfs := [[]]
    f := (decP [1, 1, 0, 0, -3, 0, 0, 0])
    fi := 1
    sb := false
    sr := 0
    ss := []
    si := 0
    qs := [(3, 4, 9, [], (decP [-1, 1, 0, 0, 1, 0, 0, 0]))]
    alts := [([.dvs 1 1 [] (decP [1, 0, 0, 0])], [[]])] }
  ⟨7, ⟨3, 0, 0⟩, 0, 1⟩ .good .good .good .good
theorem okA27 : kindOK cA27 kA27 = true := by decide +kernel

def cA28 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [1, 8, 9], [2, 4, 7], [2, 5, 8], [2, 6, 9], [3, 5, 9], [3, 6, 8]]⟩
def kA28 : Kind := .sing
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .par 3 0 1 6, .int 8 2 5 3 6 5 true, .int 9 1 8 2 6 8 true]⟩
    us := [⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 0 1 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 0, 0]), .tri 0 4 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -3, 0, 0, 0]), .tri 0 4 9, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 2, 0, 0, 0]), .tri 3 7 9, (decP [1, 1, 0, 0, -1, 0, 0, 0])⟩]
    ts := [(9, 3, 5)]
    dops := [.dvs 0 1 [1] (decP [1, 1, 0, 0, 3, 0, 0, 0])]
    dfs := [[]]
    f := (decP [1, 1, 0, 0, 3, 0, 0, 0])
    fi := 1
    sb := false
    sr := 0
    ss := []
    si := 0
    qs := [(3, 5, 9, [], (decP [1, 1, 0, 0, -1, 0, 0, 0]))]
    alts := [([.dvs 1 1 [] (decP [1, 0, 0, 0])], [[]])] }
  ⟨7, ⟨4, 0, 0⟩, 0, 1⟩ .good .good .good .good
theorem okA28 : kindOK cA28 kA28 = true := by decide +kernel

def cA29 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [1, 8, 9], [2, 4, 7], [2, 5, 8], [3, 4, 8], [3, 7, 9], [5, 6, 9]]⟩
def kA29 : Kind := .sing
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .par 3 0 1 6, .int 8 2 5 3 4 6 true, .int 9 1 8 3 7 8 true]⟩
    us := [⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 0 1 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 0, 0]), .tri 2 6 9, (decP [-1, 1, 0, 0, 1, 0, 0, 0])⟩, ⟨(decP [2, 1, 0, 0, -1, 0, 0, 0]), .tri 0 6 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 2, 0, 0, -1, 1, 0, 0, 1, 0, 0, 0]), .tri 0 4 9, (decP [1, 0, 0, 0])⟩]
    ts := [(9, 5, 6)]
    dops := [.dvs 0 1 [] (decP [1, 2, 0, 0, 1, 0, 0, 0])]
    dfs := [[]]
    f := (decP [1, 2, 0, 0, 1, 0, 0, 0])
    fi := 1
    sb := false
    sr := 0
    ss := []
    si := 0
    qs := [(5, 6, 9, [], (decP [1, 0, 0, 0]))]
    alts := [([.dvs 1 2 [0] (decP [1, 0, 0, 0])], [[2]])] }
  ⟨13, ⟨5, 0, 0⟩, 0, 4⟩ .good .good .good .good
theorem okA29 : kindOK cA29 kA29 = true := by decide +kernel

end LiftP
