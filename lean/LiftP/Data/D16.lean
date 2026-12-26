import LiftP.Kinds
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000
namespace LiftP

def cS10 : Cfg := ⟨9, [[0, 1, 2], [0, 3, 4], [0, 5, 6], [0, 7, 8], [1, 3, 5], [1, 4, 7], [1, 6, 8], [2, 3, 8], [2, 4, 6], [2, 5, 7], [3, 6, 7], [4, 5, 8]]⟩
def kS10 : Kind := .sing
  { ch := ⟨0, 1, 3, 8, [.int 2 0 1 3 8 1 true, .par 4 0 3 2, .int 5 1 3 4 8 2 true, .int 7 0 8 1 4 5 true, .int 6 0 5 1 8 7 true]⟩
    us := []
    ts := [(2, 4, 6)]
    dops := [.dvs 0 1 [] (decP [-1, 2, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0])]
    dfs := [[]]
    f := (decP [-1, 2, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0])
    fi := 1
    sb := false
    sr := 0
    ss := []
    si := 0
    qs := [(2, 4, 6, [], (decP [1, 0, 0, 0])), (2, 5, 7, [], (decP [-1, 0, 0, 0])), (3, 6, 7, [], (decP [-1, 0, 0, 0]))]
    alts := [([.lin [(0, (decP [-4, 0, 0, 0])), (1, (decP [2, 1, 0, 0, -1, 0, 0, 0]))], .dvs 4 3 [] (decP [1, 0, 0, 0])], [[3]])] }
  ⟨7, ⟨3, 0, 0⟩, 0, 4⟩ .good .good .good .good
theorem okS10 : kindOK cS10 kS10 = true := by decide +kernel

def cS11 : Cfg := ⟨9, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 7, 8], [2, 4, 7], [2, 6, 8], [3, 4, 8], [3, 5, 6]]⟩
def kS11 : Kind := .emp
  { ch := ⟨0, 1, 4, 7, [.int 2 0 1 4 7 1 true, .int 5 0 4 1 7 2 true, .int 6 0 7 1 4 5 true, .int 3 0 1 5 6 2 true, .int 8 1 5 2 6 3 true]⟩
    us := []
    ts := [(3, 4, 8)]
    ops := [.dvs 0 (-3) [] (decP [1, 0, 0, 0])]
    fss := [[3]] }
theorem okS11 : kindOK cS11 kS11 = true := by decide +kernel

def cS12 : Cfg := ⟨9, [[0, 1, 2, 3], [0, 4, 5], [0, 6, 7], [1, 4, 6], [1, 5, 8], [2, 4, 7], [2, 6, 8], [3, 4, 8], [3, 5, 7]]⟩
def kS12 : Kind := .sing
  { ch := ⟨1, 2, 4, 8, [.int 3 1 2 4 8 2 true, .int 6 1 4 2 8 3 true, .par 0 1 2 6, .int 5 0 4 1 8 0 true, .int 7 0 6 2 4 5 true]⟩
    us := []
    ts := [(3, 5, 7)]
    dops := [.dvs 0 1 [] (decP [1, 2, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0])]
    dfs := [[]]
    f := (decP [1, 2, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0])
    fi := 1
    sb := false
    sr := 0
    ss := []
    si := 0
    qs := [(3, 5, 7, [], (decP [1, 0, 0, 0]))]
    alts := [([.lin [(0, (decP [4, 0, 0, 0])), (1, (decP [-2, 1, 0, 0, -1, 0, 0, 0]))], .dvs 4 (-5) [] (decP [1, 0, 0, 0])], [[5]])] }
  ⟨11, ⟨3, 0, 0⟩, 0, 8⟩ .good .good .good .good
theorem okS12 : kindOK cS12 kS12 = true := by decide +kernel

end LiftP
