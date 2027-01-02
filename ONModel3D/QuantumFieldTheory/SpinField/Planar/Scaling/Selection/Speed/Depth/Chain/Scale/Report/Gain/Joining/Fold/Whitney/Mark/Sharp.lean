module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cutoff discards the same records for one coordinate and the whole product. The degree appears in a single prefactor, independently of the number of factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark

open Critical Filter Finset Real TreeJet TreeJet.Leaf WordJet PowerSeries Reference
open Profile (Panel base)
open scoped Classical Topology

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α c B δ : ℝ} {j k : ℕ}

theorem absorb (hc : 0 < c) (D : ℝ) : ∀ᶠ j : ℕ in atTop,
    exp (-c*j)*D ≤ exp (-(c/2)*j) := by
  simpa only [mul_comm D] using Adjust.save (half_lt_self hc) D

set_option maxHeartbeats 1600000 in
theorem sharp (k : ℕ) (C₀ : ℝ) (hc : 0 < c) (hB : 1 ≤ B)
    (ha : 0 < α) (hd : 0 < δ) :
    ∃ d ≥ k, ∀ D ≥ (1:ℝ), ∀ᶠ j : ℕ in atTop,
    ∀ (T : Panel A) (g : T.Test → X → Direction) (x : X) (q : T.Test → ℝ)
      (hg : ∀ f, Arm.Graded (g f)) (hq : T.Positive (base ∘ g)) (hp : T.Positive q),
      T.legs.card ≤ j → base ∘ g = q →
      Subword T.atoms (fun o => q (T.joint o)) T.legs (T.score q) B →
      (∀ i ∈ T.legs, (∑ o ∈ T.atoms, q (T.joint o) *
        (if C₀ < |T.score q o i| then 1 else 0)) ≤ exp (-c*j)) →
      let U := T.ordinary g q hg hq hp
      (∀ i ∈ U.legs.insertNone, ∑ o ∈ U.atoms, U.q o *
        Profile.gauge U d x o i ^ (Profile.degree d*(4*d)) ≤ D * exp (charge c/3*j)) →
      Directional T g x k (Arm.test α k j) C₀ δ (charge c) B j ∧
      testNorm k (Arm.test α k j)
        (reduced T g x k (Arm.test α k j) C₀ δ - T.series g x) ≤
          exp (-(charge c/2)*j)*(2*B)^(T.legs.card+1) := by
  obtain ⟨d,hk,ht⟩ := rare (C₀ := C₀) k hc ha hd
  refine ⟨d,hk,fun D hD => ?_⟩
  filter_upwards [ht,panel_moment (A := A) (X := X) k d hc hD hk,
    absorb (charge_pos hc) ((k:ℝ)+1)]
    with j h₁ h₂ h₃ T g x q hg hq hp hl he hs ho U hh
  have hm := h₂ T g x q hg hq hp hl hh
  have hu := h₁ (U.table x) hl hm (panel_overflow T g x q hg hq hp he ho)
  have hr : Arm.test α k j ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))
  have hh' := ((smaller (U.table x) (Nat.mul_le_mul_left 4 hk)).trans hm).trans
    (le_self_pow₀ (one_le_exp_iff.mpr (mul_nonneg (charge_pos hc).le (Nat.cast_nonneg _)))
      (by decide : 4 ≠ 0))
  have hz := panel_subword T g x q hg hq hp he hs
  have heq : -(2*charge c)*j+charge c*j = -charge c*j := by ring
  constructor
  · intro i hi
    have hx := marked_cost (U.table x) hB hz (exp_pos _).le (exp_pos _).le (exp_pos _).le hr hu hh' hi
    refine le_trans (le_of_eq (sum_congr rfl fun o h => ?_)) (hx.trans_eq ?_)
    · rw [weighted T g x q hg hq hp o h]
      rfl
    rw [← exp_add,heq,Leaf.defect]
    ring
  rw [← reduced_eq T g x q hg hq hp,← series_eq T g x q hg hq hp]
  refine (trimmed (U.table x) hB hz (exp_pos _).le (exp_pos _).le (exp_pos _).le hr hu hh').trans ?_
  rw [← exp_add,heq,← mul_assoc,mul_comm ((k:ℝ)+1)]
  exact mul_le_mul_of_nonneg_right h₃ (pow_nonneg (by have := zero_le_one.trans hB; positivity) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark
end
