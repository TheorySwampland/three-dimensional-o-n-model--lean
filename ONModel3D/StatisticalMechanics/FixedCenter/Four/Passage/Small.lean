module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage.Definition
import Mathlib.Tactic

/-! A small first-plane amplitude forces a small normalized radius.
Whenever one radius is small, the other inverse can be paid either on
its own small disk or at the fixed cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage

open MeasureTheory Four.Stream
open Leaf (Side)

variable {C a r q : ℝ}

theorem size_pos (hC : 1 ≤ C) : 0 < Spot.size C := by
  have h := zero_lt_one.trans_le hC
  unfold Spot.size
  positivity

theorem size_le (hC : 1 ≤ C) : Spot.size C ≤ 1 := by
  have h := zero_lt_one.trans_le hC
  rw [Spot.size,div_le_one (by positivity)]
  linarith

theorem weight_nonneg (ha : 0 < a) (hr : 0 ≤ r) : 0 ≤ weight a r :=
  ite_nonneg (by positivity) le_rfl

theorem weight_le (ha : 0 < a) (ha' : a ≤ 1) (h : r ≤ a ∨ q ≤ a) :
    1 + 2/r + 2/q ≤ weight a r + weight a q := by
  have h₁ : 1 ≤ 1/a := (le_div_iff₀ ha).mpr (by simpa using ha')
  have h₂ : 0 ≤ 1/a := le_trans zero_le_one h₁
  unfold weight
  rw [show 2/r = 2*(1/r) by ring, show 2/q = 2*(1/q) by ring,
    show 5/a = 5*(1/a) by ring]
  split
  · split
    · linarith only [h₁,h₂]
    · next hq => linarith only [h₁,h₂,one_div_le_one_div_of_le ha (lt_of_not_ge hq).le]
  · next hr =>
    rw [ite_eq_left (h.resolve_left hr)]
    linarith only [h₁,h₂,one_div_le_one_div_of_le ha (lt_of_not_ge hr).le]

variable {N : ℕ+} {V E : Type} (G : Graph N V E) {x : Snapshot N V E}

theorem continuous_radius (C : ℝ) (j : Spot.Site V E) : Continuous (radius G C j) :=
  (Spot.continuous_level G C j).comp continuous_fst

theorem radius_nonneg (hC : 1 ≤ C) (j : Spot.Site V E) (x : Snapshot N V E) :
    0 ≤ radius G C j x := Spot.level_nonneg G hC j x.1

theorem low_nonneg (hC : 1 ≤ C) (ha : 0 < a) (j : Spot.Site V E) (x : Snapshot N V E) :
    0 ≤ low G C a j x := weight_nonneg ha (radius_nonneg G hC j x)

theorem le_level (hC : 1 ≤ C) (x : Snapshot N V E) (p : Bool) (i : Side E) :
    radius G C (Spot.atSide G p i) x ≤ Velocity.radius G p true x i := by
  rw [Spot.radius]
  exact Spot.level_le G hC _ x.1

theorem factor_le (hq : Flow.Bounded (2*C) x.1) (i : Side E) :
    Retained.factor G x i ≤
      1 + 2 / radius G C (Spot.atSide G true i) x + 2 / radius G C (Spot.atSide G false i) x := by
  simp only [Retained.factor, Spot.radius]
  exact add_le_add (add_le_add le_rfl (Spot.ratio_le G hq _)) (Spot.ratio_le G hq _)

theorem factor_low (hC : 1 ≤ C) (hq : Flow.Bounded (2*C) x.1)
    (ha : 0 < a) (hah : a ≤ Spot.size C) (i : Side E)
    (h : Velocity.radius G true true x i < a ∨ Velocity.radius G false true x i < a) :
    Retained.factor G x i ≤ ∑ p, low G C a (Spot.atSide G p i) x := by
  rw [Fintype.sum_bool]
  refine (factor_le G hq i).trans (weight_le ha (hah.trans (size_le hC)) ?_)
  exact h.imp (fun he => (le_level G hC x true i).trans he.le)
    (fun he => (le_level G hC x false i).trans he.le)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage
end
