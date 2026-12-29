module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Thin
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rotated pairings of a thin reading

Take the supremum over rotations of the reflected pairing of a thin reading at
distance r. The exact cone and Cauchy's inequality across a rotated mirror give
the four-point inequality for this supremum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ

open Critical MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (JointDistribution)

variable {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {F G Z : Field 2 → ℝ} {R r θ x d : ℝ}

private theorem cross_mean_at (hs : Setting μ M W) (hF : Thin μ R F) (hG : Thin μ R G)
    (hr : 0 < r) : 2 * cross μ 0 F G ![r, 0, 0] ≤
      cross μ 0 F F ![r, 0, 0] + cross μ 0 G G ![r, 0, 0] := by
  have h := hs.cross_mean (hF.half (half_pos hr)) (hG.half (half_pos hr))
  have hz : (0 : Point 2) = ![0, 0, 0] := by
    ext k
    fin_cases k <;> rfl
  rw [hz, hs.cross_shift hF.measurable hG.measurable, hs.cross_shift hF.measurable hF.measurable,
    hs.cross_shift hG.measurable hG.measurable, zero_add, mul_div_cancel₀ r two_ne_zero] at h
  exact h

/-- A displacement at angle a becomes normal after opposite rotations. -/
private theorem cross_turn (hs : Setting μ M W) (hZ : Thin μ R Z) (r a : ℝ) :
    cross μ 0 Z Z ![r * Real.cos a, r * Real.sin a, 0] =
      cross μ 0 (fun ω => Z ((turn (-a)).act ω)) (fun ω => Z ((turn a).act ω)) ![r, 0, 0] := by
  have hm : Measurable fun ω => Z ((mirror 0).act ω) *
      Z ((shift (-![r * Real.cos a, r * Real.sin a, 0])).act ω) :=
    (hZ.measurable.comp (mirror 0).continuous_act.measurable).mul
      (hZ.measurable.comp (shift _).continuous_act.measurable)
  rw [cross, cross, ← hs.invariant (turn a) hm]
  refine integral_congr_ae (.of_forall fun ω => congrArg₂ (fun u v => Z u * Z v)
    (Move.act_comm (fun x => ?_) ω) (Move.act_comm (fun x => ?_) ω))
  · rw [turn_point (-a)]
    ext j
    rw [mirror_point]
    fin_cases j <;> simp [mirror_point, turn_point]
    ring
  · rw [shift_point, shift_point, turn_point, turn_point]
    ext j
    fin_cases j <;> simp <;> ring

private theorem turn_turn (Z : Field 2 → ℝ) (a b : ℝ) (ω : Field 2) :
    Z ((turn a).act ((turn b).act ω)) = Z ((turn (a + b)).act ω) := by
  refine congrArg Z (Move.act_act (fun x => ?_) ω)
  rw [turn_point, turn_point, turn_point, Real.cos_add, Real.sin_add]
  ext j
  fin_cases j <;> simp <;> ring

/-- The pairing of a rotated copy at distance r. -/
def spin (μ : FieldLaw 2) (Z : Field 2 → ℝ) (θ r : ℝ) : ℝ :=
  cross μ 0 (fun ω => Z ((turn θ).act ω)) (fun ω => Z ((turn θ).act ω)) ![r, 0, 0]

theorem spin_le (hZ : Thin μ R Z) (θ r : ℝ) : spin μ Z θ r ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ.toMeasure) (C := 1)
    (f := fun ω => Z ((turn θ).act ((mirror 0).act ω)) *
      Z ((turn θ).act ((shift (-![r, 0, 0])).act ω))) (.of_forall fun ω => by
    rw [norm_mul]
    exact (mul_le_mul (hZ.bound _) (hZ.bound _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  rw [probReal_univ, mul_one] at h
  exact (le_abs_self _).trans h

theorem spin_bdd (hZ : Thin μ R Z) (r : ℝ) :
    BddAbove (Set.range fun θ => spin μ Z θ r) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact spin_le hZ θ r

private theorem corner (hs : Setting μ M W) (hZ : Thin μ R Z) (θ : ℝ) (hx : 0 < x) (d : ℝ) :
    cross μ 0 (fun ω => Z ((turn θ).act ω)) (fun ω => Z ((turn θ).act ω)) ![x, d, 0] ≤
      ⨆ a, spin μ Z a (√(x ^ 2 + d ^ 2)) := by
  let ζ : ℂ := ⟨x, d⟩
  have hn : ‖ζ‖ = √(x ^ 2 + d ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]
    ring_nf
  have hr : 0 < √(x ^ 2 + d ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hc : √(x ^ 2 + d ^ 2) * Real.cos ζ.arg = x := by
    rw [← hn, Complex.norm_mul_cos_arg]
  have hd : √(x ^ 2 + d ^ 2) * Real.sin ζ.arg = d := by
    rw [← hn, Complex.norm_mul_sin_arg]
  have h := cross_turn hs (hZ.turn hs θ) (√(x ^ 2 + d ^ 2)) ζ.arg
  rw [hc, hd] at h
  rw [h]
  have hm := cross_mean_at hs ((hZ.turn hs θ).turn hs (-ζ.arg)) ((hZ.turn hs θ).turn hs ζ.arg) hr
  simp only [turn_turn] at hm ⊢
  have h₁ := le_ciSup (spin_bdd hZ (√(x ^ 2 + d ^ 2))) (θ + -ζ.arg)
  have h₂ := le_ciSup (spin_bdd hZ (√(x ^ 2 + d ^ 2))) (θ + ζ.arg)
  unfold spin at h₁ h₂
  unfold spin
  linarith only [hm, h₁, h₂]

theorem spin_four (hs : Setting μ M W) (hZ : Thin μ R Z) (hd : 0 < d) (hx : d < x) :
    4 * (⨆ a, spin μ Z a x) ≤ (⨆ a, spin μ Z a (x + d)) + (⨆ a, spin μ Z a (x - d)) +
      2 * ⨆ a, spin μ Z a (√(x ^ 2 + d ^ 2)) := by
  rw [← le_div_iff₀' four_pos]
  refine ciSup_le fun θ => ?_
  rw [le_div_iff₀' four_pos]
  have hT := hZ.turn hs θ
  have hf := hs.four (hT.half (half_pos (sub_pos.mpr hx))) hd.le le_rfl
  simp only [hs.cross_shift hT.measurable hT.measurable, mul_div_cancel₀ _ (two_ne_zero' ℝ)] at hf
  rw [show d + (x - d) = x by ring, show d + d + (x - d) = x + d by ring,
    show d - d + (x - d) = x - d by ring] at hf
  have h₁ := le_ciSup (spin_bdd hZ (x + d)) θ
  have h₂ := le_ciSup (spin_bdd hZ (x - d)) θ
  have h₃ := corner hs hZ θ (hd.trans hx) d
  have h₄ := corner hs hZ θ (hd.trans hx) (-d)
  rw [neg_sq] at h₄
  change 4 * spin μ Z θ x ≤ spin μ Z θ (x + d) + spin μ Z θ (x - d) + _ + _ at hf
  linarith only [hf, h₁, h₂, h₃, h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ
end
