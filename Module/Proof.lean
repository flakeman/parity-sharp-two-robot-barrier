import Lean.Elab.Tactic.Omega

namespace ParityBarrier

def Feasible (lx ux ly uy c d p x y : Int) : Prop :=
  lx ≤ x ∧ x ≤ ux ∧ ly ≤ y ∧ y ≤ uy ∧ c ≤ y - x ∧ y - x ≤ d ∧
    ∃ q : Int, y - x = p + 2 * q

def lowerGap (ux ly c : Int) : Int :=
  if c ≤ ly - ux then ly - ux else c

def leastGap (ux ly c p : Int) : Int :=
  p + 2 * ((lowerGap ux ly c - p + 1) / 2)

theorem least_gap_attained (lx ux ly uy c d p : Int)
    (h : ∃ x y : Int, Feasible lx ux ly uy c d p x y) :
    (∃ x y : Int, Feasible lx ux ly uy c d p x y ∧
      y - x = leastGap ux ly c p) ∧
    (∀ x y : Int, Feasible lx ux ly uy c d p x y →
      leastGap ux ly c p ≤ y - x) := by
  let L := lowerGap ux ly c
  let k := (L - p + 1) / 2
  let m := p + 2 * k
  have hk : 2 * k ≤ L - p + 1 ∧ L - p + 1 < 2 * k + 2 := by
    dsimp only [k]
    omega
  have hm : m = p + 2 * k := rfl
  have hc : c ≤ L := by
    change c ≤ (if c ≤ ly - ux then ly - ux else c)
    split <;> omega
  have hloc : ly - ux ≤ L := by
    change ly - ux ≤ (if c ≤ ly - ux then ly - ux else c)
    split <;> omega
  have hmin (x y : Int) (hf : Feasible lx ux ly uy c d p x y) :
      m ≤ y - x := by
    rcases hf with ⟨hxl, hxu, hyl, hyu, hrl, hru, q, hq⟩
    have hL : L ≤ y - x := by
      change (if c ≤ ly - ux then ly - ux else c) ≤ y - x
      split <;> omega
    omega
  obtain ⟨xw, yw, hw⟩ := h
  have hmw := hmin xw yw hw
  rcases hw with ⟨hwxl, hwxu, hwyl, hwyu, hwrl, hwru, qw, hwq⟩
  have hmLow : L ≤ m := by omega
  have hmHigh : m ≤ uy - lx := by omega
  have hmSensor : m ≤ d := by omega
  have hReach : ∃ x y : Int, Feasible lx ux ly uy c d p x y ∧ y - x = m := by
    by_cases hx : ly - m ≤ lx
    · refine ⟨lx, lx + m, ?_, by omega⟩
      unfold Feasible
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨k, ?_⟩⟩ <;> omega
    · refine ⟨ly - m, ly, ?_, by omega⟩
      unfold Feasible
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨k, ?_⟩⟩ <;> omega
  exact ⟨hReach, hmin⟩

theorem robust_barrier_iff (lx ux ly uy c d p t : Int)
    (h : ∃ x y : Int, Feasible lx ux ly uy c d p x y) :
    (∀ x y : Int, Feasible lx ux ly uy c d p x y → 0 ≤ y - x - t) ↔
      t ≤ leastGap ux ly c p := by
  obtain ⟨⟨x, y, hf, heq⟩, hmin⟩ := least_gap_attained lx ux ly uy c d p h
  constructor
  · intro hsafe
    have ht := hsafe x y hf
    omega
  · intro ht a b hab
    have hg := hmin a b hab
    omega

end ParityBarrier
