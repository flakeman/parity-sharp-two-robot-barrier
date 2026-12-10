import Lean.Elab.Tactic.Omega

namespace ParityBarrier

def Feasible (lx ux ly uy c d p x y : Int) : Prop :=
  lx ≤ x ∧ x ≤ ux ∧ ly ≤ y ∧ y ≤ uy ∧ c ≤ y - x ∧ y - x ≤ d ∧
    ∃ q : Int, y - x = p + 2 * q

def lowerGap (ux ly c : Int) : Int :=
  if c ≤ ly - ux then ly - ux else c

def leastGap (ux ly c p : Int) : Int :=
  p + 2 * ((lowerGap ux ly c - p + 1) / 2)

-- Prove both targets by adding a theorem of type Challenge.
def Challenge : Prop :=
  ∀ (lx ux ly uy c d p : Int),
    (∃ x y : Int, Feasible lx ux ly uy c d p x y) →
    (∃ x y : Int, Feasible lx ux ly uy c d p x y ∧
      y - x = leastGap ux ly c p) ∧
    (∀ t : Int,
      (∀ x y : Int, Feasible lx ux ly uy c d p x y → 0 ≤ y - x - t) ↔
        t ≤ leastGap ux ly c p)

end ParityBarrier
