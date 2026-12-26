import Radix.Space
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000
namespace Radix
open LiftP

def cW37 : Cfg := ⟨12, [[0, 1, 2, 3, 4], [0, 5, 10], [0, 6, 9], [0, 7, 8], [1, 5, 8], [1, 6, 7], [1, 10, 11], [2, 5, 9], [2, 6, 8], [2, 7, 11], [3, 6, 10], [3, 8, 9], [4, 5, 7], [4, 6, 11], [4, 9, 10]]⟩
def eW37 : ECert :=
  { ch := ⟨0, 3, 6, 8, [.int 9 0 6 3 8 6 true, .int 2 0 3 6 8 9 true, .par 4 0 2 9, .int 10 3 6 9 4 2 true, .int 5 2 9 0 10 4 true, .int 1 0 2 8 5 10 true, .int 7 0 8 6 1 5 true, .int 11 1 10 2 7 1 true]⟩
    us := []
    ts := [(7, 4, 5), (11, 4, 6)]
    ops := [.lin [(0, (decP [-255, 3, 0, 0, 1665, 2, 0, 0, -1518, 1, 0, 0, 602, 0, 0, 0])), (1, (decP [765, 2, 0, 0, -1935, 1, 0, 0, 639, 0, 0, 0]))], .dvs 2 37 [] (decP [1, 0, 0, 0])]
    fss := [[37]] }
def wW37 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨1, 23, 0⟩, ⟨1, 1, 0⟩, ⟨0, 1, 0⟩, ⟨1, 32, 0⟩, ⟨1, 7, 31⟩, ⟨0, 0, 1⟩, ⟨1, 23, 23⟩, ⟨1, 1, 1⟩, ⟨1, 0, 1⟩, ⟨0, 1, 15⟩, ⟨1, 32, 24⟩]
theorem okW37 : eW37.ok cW37 = true := by decide +kernel
theorem srW37 : srB 37 cW37 wW37 = true := by decide +kernel
theorem smW37 : simpleB cW37 = true := by decide +kernel

def cW41 : Cfg := ⟨12, [[0, 1, 2, 3, 4], [0, 5, 10], [0, 6, 9], [0, 7, 8], [1, 5, 8], [1, 6, 7], [2, 5, 9], [2, 6, 8], [2, 10, 11], [3, 5, 6], [3, 7, 10], [4, 5, 7], [4, 6, 11], [4, 9, 10], [8, 9, 11]]⟩
def eW41 : ECert :=
  { ch := ⟨0, 3, 5, 7, [.int 10 0 5 3 7 5 true, .int 4 0 3 5 7 10 true, .par 8 0 7 4, .int 1 0 3 5 8 4 true, .int 6 3 5 7 1 8 true, .int 9 4 10 0 6 1 true, .int 2 0 3 5 9 6 true, .int 11 2 10 4 6 2 true]⟩
    us := []
    ts := [(2, 6, 8), (11, 8, 9)]
    ops := [.lin [(0, (decP [-7, 3, 0, 0, -40, 2, 0, 0, -46, 1, 0, 0, 28, 0, 0, 0])), (1, (decP [7, 2, 0, 0, 12, 1, 0, 0, -23, 0, 0, 0]))], .dvs 2 41 [] (decP [1, 0, 0, 0])]
    fss := [[41]] }
def wW41 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨1, 38, 0⟩, ⟨1, 9, 0⟩, ⟨0, 1, 0⟩, ⟨1, 1, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 31⟩, ⟨1, 1, 1⟩, ⟨1, 38, 38⟩, ⟨1, 9, 33⟩, ⟨1, 0, 1⟩, ⟨1, 35, 29⟩]
theorem okW41 : eW41.ok cW41 = true := by decide +kernel
theorem srW41 : srB 41 cW41 wW41 = true := by decide +kernel
theorem smW41 : simpleB cW41 = true := by decide +kernel

def cW43 : Cfg := ⟨12, [[0, 1, 2, 3, 4], [0, 5, 10], [0, 6, 9], [0, 7, 8], [1, 5, 8], [1, 6, 7], [2, 5, 9], [2, 6, 8], [2, 10, 11], [3, 6, 10], [3, 8, 9], [4, 5, 6], [4, 7, 10], [4, 9, 11], [5, 7, 11]]⟩
def eW43 : ECert :=
  { ch := ⟨0, 3, 6, 8, [.int 9 0 6 3 8 6 true, .int 2 0 3 6 8 9 true, .par 7 0 8 2, .int 1 0 2 6 7 2 true, .int 5 2 9 8 1 7 true, .int 10 3 6 0 5 1 true, .int 4 0 2 6 5 10 true, .int 11 2 10 4 9 10 true]⟩
    us := []
    ts := [(4, 7, 10), (11, 5, 7)]
    ops := [.lin [(0, (decP [-9, 1, 0, 0, 22, 0, 0, 0])), (1, (decP [9, 2, 0, 0, 14, 1, 0, 0, -7, 0, 0, 0]))], .dvs 2 43 [] (decP [1, 0, 0, 0])]
    fss := [[43]] }
def wW43 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨1, 14, 0⟩, ⟨1, 1, 0⟩, ⟨0, 1, 0⟩, ⟨1, 25, 0⟩, ⟨1, 25, 19⟩, ⟨0, 0, 1⟩, ⟨1, 14, 14⟩, ⟨1, 1, 1⟩, ⟨1, 0, 1⟩, ⟨0, 1, 30⟩, ⟨1, 28, 36⟩]
theorem okW43 : eW43.ok cW43 = true := by decide +kernel
theorem srW43 : srB 43 cW43 wW43 = true := by decide +kernel
theorem smW43 : simpleB cW43 = true := by decide +kernel

def cW47 : Cfg := ⟨12, [[0, 1, 2, 3, 4], [0, 5, 9], [0, 6, 7, 8], [1, 5, 7], [1, 6, 9], [1, 8, 11], [2, 5, 10], [2, 7, 9], [3, 5, 8], [3, 7, 10], [4, 5, 6], [4, 8, 10], [4, 9, 11], [6, 10, 11]]⟩
def eW47 : ECert :=
  { ch := ⟨0, 1, 5, 6, [.int 4 0 1 5 6 1 true, .int 7 0 6 1 5 4 true, .int 9 0 5 1 6 7 true, .int 2 0 1 7 9 4 true, .par 3 0 1 9, .int 8 0 6 5 3 2 true, .int 10 2 5 4 8 3 true, .int 11 1 8 4 9 10 true]⟩
    us := []
    ts := [(10, 7, 3), (11, 6, 10)]
    ops := [.lin [(0, (decP [-25, 1, 0, 0, 60, 0, 0, 0])), (1, (decP [-5, 1, 0, 0, 17, 0, 0, 0]))], .dvs 2 94 [] (decP [1, 0, 0, 0])]
    fss := [[2, 47]] }
def wW47 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 46, 0⟩, ⟨1, 8, 0⟩, ⟨1, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨0, 1, 1⟩, ⟨1, 8, 8⟩, ⟨1, 0, 1⟩, ⟨1, 46, 38⟩, ⟨1, 40, 8⟩]
theorem okW47 : eW47.ok cW47 = true := by decide +kernel
theorem srW47 : srB 47 cW47 wW47 = true := by decide +kernel
theorem smW47 : simpleB cW47 = true := by decide +kernel

end Radix
