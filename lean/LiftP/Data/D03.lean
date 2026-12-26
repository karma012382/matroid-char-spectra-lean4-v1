import LiftP.Kinds
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000
namespace LiftP

def cA30 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [1, 8, 9], [2, 4, 7], [2, 5, 8], [3, 4, 9], [3, 6, 8], [5, 6, 9]]⟩
def kA30 : Kind := .sing
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .par 3 0 1 6, .int 8 2 5 3 6 5 true, .int 9 1 8 3 4 8 true]⟩
    us := [⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 0 1 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 0, 0]), .tri 0 4 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [3, 1, 0, 0, -1, 0, 0, 0]), .tri 0 6 9, (decP [1, 0, 0, 0])⟩]
    ts := [(9, 5, 6)]
    dops := [.dvs 0 1 [] (decP [3, 1, 0, 0, 1, 0, 0, 0])]
    dfs := [[]]
    f := (decP [3, 1, 0, 0, 1, 0, 0, 0])
    fi := 1
    sb := false
    sr := 0
    ss := []
    si := 0
    qs := [(5, 6, 9, [], (decP [1, 0, 0, 0]))]
    alts := [([.dvs 1 3 [] (decP [1, 0, 0, 0])], [[3]])] }
  ⟨7, ⟨2, 0, 0⟩, 0, 5⟩ .good .good .good .good
theorem okA30 : kindOK cA30 kA30 = true := by decide +kernel

def cA31 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [1, 8, 9], [2, 4, 7], [2, 5, 8], [3, 4, 9], [3, 7, 8], [5, 6, 9]]⟩
def kA31 : Kind := .sing
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .par 3 0 1 6, .int 8 2 5 3 7 6 true, .int 9 1 8 3 4 8 true]⟩
    us := [⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 0 1 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 0, 0]), .tri 3 5 6, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -2, 0, 0, 0]), .tri 0 4 9, (decP [-1, 1, 0, 0])⟩, ⟨(decP [1, 2, 0, 0, -3, 1, 0, 0, 1, 0, 0, 0]), .tri 0 6 9, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -3, 0, 0, 0]), .tri 2 6 9, (decP [1, 1, 0, 0, -1, 0, 0, 0])⟩]
    ts := [(9, 5, 6)]
    dops := [.dvs 0 (-1) [] (decP [1, 2, 0, 0, -2, 1, 0, 0, -1, 0, 0, 0])]
    dfs := [[]]
    f := (decP [1, 2, 0, 0, -2, 1, 0, 0, -1, 0, 0, 0])
    fi := 1
    sb := false
    sr := 0
    ss := []
    si := 0
    qs := [(5, 6, 9, [], (decP [-1, 0, 0, 0]))]
    alts := [([.dvs 1 2 [1] (decP [1, 0, 0, 0])], [[2]])] }
  ⟨7, ⟨4, 0, 0⟩, 0, 6⟩ .good .good .good .good
theorem okA31 : kindOK cA31 kA31 = true := by decide +kernel

def cA32 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [1, 8, 9], [2, 4, 7], [2, 5, 8], [3, 6, 8], [3, 7, 9], [5, 6, 9]]⟩
def kA32 : Kind := .sing
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .par 3 0 1 6, .int 8 2 5 3 6 5 true, .int 9 1 8 3 7 8 true]⟩
    us := [⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 0 1 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 0, 0]), .tri 0 4 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 2, 0, 0, 1, 0, 0, 0]), .tri 0 4 9, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 2, 0, 0, 0]), .tri 2 6 9, (decP [-1, 1, 0, 0, 1, 0, 0, 0])⟩]
    ts := [(9, 5, 6)]
    dops := [.dvs 0 1 [] (decP [1, 2, 0, 0, 1, 1, 0, 0, 2, 0, 0, 0])]
    dfs := [[]]
    f := (decP [1, 2, 0, 0, 1, 1, 0, 0, 2, 0, 0, 0])
    fi := 1
    sb := false
    sr := 0
    ss := []
    si := 0
    qs := [(5, 6, 9, [], (decP [1, 0, 0, 0]))]
    alts := [([.dvs 0 1 [] (decP [1, 2, 0, 0, 1, 1, 0, 0, 2, 0, 0, 0]), .dvs 1 1 [] (decP [2, 1, 0, 0, 1, 0, 0, 0]), .lin [(4, (decP [2, 0, 0, 0])), (5, (decP [-1, 1, 0, 0]))], .dvs 6 1 [] (decP [1, 1, 0, 0, 4, 0, 0, 0]), .lin [(7, (decP [2, 0, 0, 0])), (5, (decP [-1, 0, 0, 0]))], .dvs 8 7 [] (decP [1, 0, 0, 0])], [[], [], [], [7]])] }
  ⟨11, ⟨4, 0, 0⟩, 0, 5⟩ (.fail [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 3, 0⟩, ⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 6⟩, ⟨1, 5, 6⟩] [(0, 1, 2, 4, 0), (0, 1, 3, 6, 0), (0, 4, 5, 3, 0), (0, 6, 7, 4, 0), (1, 4, 6, 3, 0), (1, 5, 7, 6, 0), (1, 8, 9, 3, 0), (2, 4, 7, 4, 0), (2, 5, 8, 5, (-1)), (3, 6, 8, 2, 1), (3, 7, 9, 6, (-2)), (5, 6, 9, 1, 0)]) .good .good .good
theorem okA32 : kindOK cA32 kA32 = true := by decide +kernel

def cA33 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [1, 8, 9], [2, 4, 7, 8], [2, 5, 6, 9], [3, 4, 9], [3, 5, 8]]⟩
def kA33 : Kind := .emp
  { ch := ⟨0, 2, 4, 9, [.int 3 0 2 4 9 2 true, .int 5 0 4 2 9 3 true, .int 8 2 4 3 5 9 true, .int 1 0 2 8 9 5 true, .int 6 1 4 2 5 1 true, .int 7 0 6 1 5 6 true]⟩
    us := [⟨[], .tri 3 4 7, (decP [1, 0, 0, 0])⟩]
    ts := []
    ops := [.dvs 0 1 [0] (decP [1, 0, 0, 0])]
    fss := [[]] }
theorem okA33 : kindOK cA33 kA33 = true := by decide +kernel

def cA34 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [1, 8, 9], [2, 4, 7, 8], [2, 5, 6, 9], [3, 4, 9], [3, 6, 8]]⟩
def kA34 : Kind := .emp
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .par 3 0 1 6, .int 8 2 4 3 6 5 true, .int 9 1 8 2 5 8 true]⟩
    us := [⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 0 1 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 0, 0]), .tri 3 5 6, (decP [-1, 0, 0, 0])⟩, ⟨(decP [2, 1, 0, 0, -1, 0, 0, 0]), .tri 0 6 9, (decP [-1, 0, 0, 0])⟩]
    ts := [(6, 2, 5)]
    ops := [.dvs 0 2 [] (decP [1, 0, 0, 0])]
    fss := [[2]] }
theorem okA34 : kindOK cA34 kA34 = true := by decide +kernel

def cA35 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [1, 8, 9], [2, 4, 7, 8], [2, 5, 9], [3, 4, 9], [3, 5, 6, 8]]⟩
def kA35 : Kind := .free ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .int 3 0 1 5 6 2 true, .int 8 2 4 3 5 2 true, .int 9 1 8 2 5 8 true]⟩ 7 ⟨0, 0, 0⟩
theorem okA35 : kindOK cA35 kA35 = true := by decide +kernel

def cA36 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [1, 8, 9], [2, 4, 7, 8], [2, 5, 9], [3, 4, 9], [3, 6, 8]]⟩
def kA36 : Kind := .free ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .par 3 0 1 6, .int 8 2 4 3 6 5 true, .int 9 1 8 2 5 8 true]⟩ 7 ⟨2, 0, 0⟩
theorem okA36 : kindOK cA36 kA36 = true := by decide +kernel

def cA37 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [1, 8, 9], [2, 4, 7, 8], [2, 5, 9], [3, 5, 6, 8], [3, 7, 9]]⟩
def kA37 : Kind := .emp
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .int 3 0 1 5 6 2 true, .int 8 2 4 3 5 2 true, .int 9 1 8 2 5 8 true]⟩
    us := [⟨[], .tri 3 4 9, (decP [1, 0, 0, 0])⟩]
    ts := []
    ops := [.dvs 0 1 [0] (decP [1, 0, 0, 0])]
    fss := [[]] }
theorem okA37 : kindOK cA37 kA37 = true := by decide +kernel

def cA38 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [1, 8, 9], [2, 4, 7, 8], [2, 5, 9], [3, 6, 8], [3, 7, 9]]⟩
def kA38 : Kind := .emp
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .par 3 0 1 6, .int 8 2 4 3 6 5 true, .int 9 1 8 2 5 8 true]⟩
    us := [⟨[], .tri 3 4 9, (decP [1, 0, 0, 0])⟩]
    ts := []
    ops := [.dvs 0 1 [0] (decP [1, 0, 0, 0])]
    fss := [[]] }
theorem okA38 : kindOK cA38 kA38 = true := by decide +kernel

def cA39 : Cfg := ⟨10, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7], [1, 8, 9], [2, 4, 8], [2, 5, 9], [3, 4, 9], [3, 7, 8], [5, 6, 8]]⟩
def kA39 : Kind := .sing
  { ch := ⟨0, 1, 4, 7, [.int 5 0 4 1 7 4 true, .int 6 0 7 1 4 5 true, .par 2 0 1 6, .int 8 2 4 5 6 2 true, .int 3 0 1 7 8 2 true, .int 9 1 8 2 5 3 true]⟩
    us := [⟨(decP [1, 1, 0, 0]), .par 0, (decP [1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, -1, 0, 0, 0]), .tri 2 3 4, (decP [1, 1, 0, 0, 1, 0, 0, 0])⟩, ⟨(decP [1, 1, 0, 0, 1, 0, 0, 0]), .tri 0 1 8, (decP [-1, 0, 0, 0])⟩, ⟨(decP [1, 2, 0, 0, 1, 0, 0, 0]), .tri 3 6 9, (decP [-1, 1, 0, 0, -1, 0, 0, 0])⟩, ⟨(decP [1, 2, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0]), .tri 0 6 9, (decP [1, 0, 0, 0])⟩]
    ts := [(9, 3, 4)]
    dops := [.dvs 0 (-1) [2] (decP [1, 2, 0, 0, -1, 1, 0, 0, 1, 0, 0, 0])]
    dfs := [[]]
    f := (decP [1, 2, 0, 0, -1, 1, 0, 0, 1, 0, 0, 0])
    fi := 1
    sb := false
    sr := 0
    ss := []
    si := 0
    qs := [(3, 4, 9, [], (decP [-1, 1, 0, 0, -1, 0, 0, 0]))]
    alts := [([.dvs 0 1 [] (decP [1, 2, 0, 0, -1, 1, 0, 0, 1, 0, 0, 0]), .dvs 1 1 [] (decP [2, 1, 0, 0, -1, 0, 0, 0]), .lin [(4, (decP [2, 0, 0, 0])), (5, (decP [-1, 1, 0, 0]))], .dvs 6 (-1) [] (decP [1, 1, 0, 0, -2, 0, 0, 0]), .lin [(7, (decP [2, 0, 0, 0])), (5, (decP [-1, 0, 0, 0]))], .dvs 8 (-3) [] (decP [1, 0, 0, 0])], [[], [], [], [3]])] }
  ⟨7, ⟨3, 0, 0⟩, 0, 3⟩ .good .good .good .good
theorem okA39 : kindOK cA39 kA39 = true := by decide +kernel

end LiftP
