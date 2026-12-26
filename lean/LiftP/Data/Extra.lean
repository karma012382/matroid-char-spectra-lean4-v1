import LiftP.Data.D01
import LiftP.Data.D02
import LiftP.Data.D05
import LiftP.Data.D07
import LiftP.Data.D10
import LiftP.Data.D15
import LiftP.Data.D16
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000
namespace LiftP

def cP11 : Cfg := ⟨11, [[0, 1, 4, 10], [0, 2, 5], [0, 3, 7], [1, 2, 7, 9], [1, 3, 5, 6], [2, 3, 4], [2, 6, 8, 10], [4, 6, 7], [4, 8, 9], [5, 7, 8], [5, 9, 10]]⟩
def eP11 : ECert :=
  { ch := ⟨0, 1, 2, 3, [.int 4 0 1 2 3 1 true, .int 5 0 2 1 3 4 true, .int 7 0 3 1 2 5 true, .int 6 1 3 4 7 5 true, .int 8 2 6 5 7 6 true, .int 9 1 2 4 8 6 true, .int 10 0 1 2 6 9 true]⟩
    us := []
    ts := [(10, 5, 9)]
    ops := [.dvs 0 7 [] (decP [1, 0, 0, 0])]
    fss := [[7]] }
theorem okP11 : eP11.ok cP11 = true := by decide +kernel
theorem fssP11 : flat eP11.fss = [7] := rfl
def ptsP11 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨1, 1, 0⟩, ⟨1, 0, 1⟩, ⟨1, 2, 1⟩, ⟨0, 1, 1⟩, ⟨1, 2, 3⟩, ⟨0, 1, 3⟩, ⟨1, 2, 0⟩]
theorem srP11 : srB 7 cP11 ptsP11 = true := by decide +kernel

def wA105 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 2, 0⟩, ⟨1, 1, 1⟩, ⟨4, 0, 2⟩, ⟨1, 2, 1⟩, ⟨0, 1, 1⟩, ⟨4, 4, 2⟩, ⟨1, 3, 2⟩]
theorem srA105 : srB 5 cA105 wA105 = true := by decide +kernel

def wA19 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨2, 2, 0⟩, ⟨1, 2, 0⟩, ⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩, ⟨1, 1, 2⟩]
theorem srA19 : srB 3 cA19 wA19 = true := by decide +kernel

def wA21 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 0, 2⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 1, 2⟩, ⟨2, 1, 2⟩]
theorem srA21 : srB 3 cA21 wA21 = true := by decide +kernel

def wA59 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨4, 4, 0⟩, ⟨1, 4, 0⟩, ⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨4, 1, 4⟩, ⟨3, 1, 2⟩]
theorem srA59 : srB 5 cA59 wA59 = true := by decide +kernel

def wA77 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨4, 4, 0⟩, ⟨1, 4, 0⟩, ⟨0, 0, 1⟩, ⟨3, 0, 4⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨3, 2, 4⟩, ⟨2, 1, 3⟩]
theorem srA77 : srB 5 cA77 wA77 = true := by decide +kernel

def wS1 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩]
theorem srS1 : srB 2 cS1 wS1 = true := by decide +kernel

def wS11 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨2, 2, 0⟩, ⟨1, 2, 0⟩, ⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩, ⟨1, 2, 1⟩]
theorem srS11 : srB 3 cS11 wS11 = true := by decide +kernel

end LiftP
