module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Turn
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Peak
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A thin reading has no reflected norm

The decay of correlations is uniform over the rotated copies of a thin
reading. By the four-point inequality its reflected pairing is at most zero at
every distance, since a line has no capacity in three dimensions. Hence a thin
reading is orthogonal to every reading of a half space away from the axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ

open Critical MeasureTheory ProbabilityTheory Filter QFTInfra.Foundation
open Recovery.Strong.Magnetic (info info_le le_exterior)
open Recovery.Smooth.Exterior (core outside)
open QFTInfra.WightmanAxiom (JointDistribution)
open scoped Topology

variable {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {F Z : Field 2 → ℝ} {R r s : ℝ}

private theorem spin_bound {C : ℝ} (hC : Recovery.Smooth.Exterior.Bounded μ C)
    (hs : Setting μ M W) (hZ : Thin μ R Z) (hr : 2 * (|R| + 1) ≤ r - 1) (θ : ℝ) :
    |spin μ Z θ r| ≤ C * √((|R| + 1) / (r - 1)) := by
  have hT := hZ.turn hs θ
  let T (ω : Field 2) := Z ((turn θ).act ω)
  let X (ω : Field 2) := T ((mirror 0).act ω)
  let Y (ω : Field 2) := T ((shift (-![r, 0, 0])).act ω)
  have hR : 0 < |R| + 1 := by positivity
  have hX : Measurable[info (core (|R| + 1))] X := by
    refine Move.act_local (hT.seen 1 one_pos) fun x hx => ?_
    obtain ⟨h₀, h₁, h₂⟩ := hx
    rw [mirror_point] at h₀ h₁ h₂
    refine (pi_norm_le_iff_of_nonneg hR.le).mpr fun k => ?_
    have ha := le_abs_self R
    have ha' := abs_nonneg R
    fin_cases k
    · have h₃ : |x 0| < 1 := by simpa using h₀
      exact h₃.le.trans (by linarith only [ha'])
    · have h₃ : |x 1| < 1 := by simpa using h₁
      exact h₃.le.trans (by linarith only [ha'])
    · have h₃ : |x 2| < R := by simpa using h₂
      exact h₃.le.trans (by linarith only [ha])
  have hY : Measurable[info (outside (r - 1))] Y := by
    refine Move.act_local (hT.seen 1 one_pos) fun x hx => ?_
    rw [shift_point] at hx
    have h₀ : |x 0 + -r| < 1 := hx.1
    have h₁ : |x 0| ≤ ‖x‖ := norm_le_pi_norm x 0
    change r - 1 ≤ ‖x‖
    linarith only [(abs_lt.mp h₀).1, h₁, le_abs_self (x 0)]
  have h := (hC (|R| + 1) (r - 1) hR hr X Y 1 1 (hX.mono (le_exterior _) le_rfl)
    (hY.mono (le_exterior _) le_rfl) (.of_forall fun _ => hT.bound _)
    (.of_forall fun _ => hT.bound _)).1
  have hm : ∫ ω, X ω ∂μ.toMeasure = 0 :=
    (hs.invariant (mirror 0) hT.measurable).trans hT.mean
  rw [covariance_eq_sub (hT.memLp _) (hT.memLp _), hm, zero_mul, sub_zero, mul_one, mul_one] at h
  exact h

private theorem spin_decay (hs : Setting μ M W) (hZ : Thin μ R Z) :
    Tendsto (fun r => ⨆ a, spin μ Z a r) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := hs.far
  have he : Tendsto (fun r : ℝ => C * √((|R| + 1) / (r - 1))) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := |R| + 1)).div_atTop
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)).sqrt.const_mul C
    rw [Real.sqrt_zero, mul_zero] at h
    exact h
  refine squeeze_zero_norm' ?_ he
  filter_upwards [eventually_ge_atTop (2 * (|R| + 1) + 1)] with r hr
  have hb := spin_bound hC hs hZ (r := r) (by linarith only [hr])
  exact abs_le.mpr ⟨(abs_le.mp (hb 0)).1.trans (le_ciSup (spin_bdd hZ r) 0),
    ciSup_le fun θ => (abs_le.mp (hb θ)).2⟩

theorem Setting.thin_zero (hs : Setting μ M W) (hZ : Thin μ R Z) (hr : 0 < r) :
    cross μ 0 Z Z ![r, 0, 0] = 0 := by
  refine le_antisymm ?_ ?_
  · have h := nonpos_of_four (M := fun r => ⨆ a, spin μ Z a r) (C := 1)
      (fun x _ => ciSup_le fun θ => spin_le hZ θ x) (spin_decay hs hZ)
      (fun x d hd hx => spin_four hs hZ hd hx) hr
    refine le_trans (le_of_eq ?_) ((le_ciSup (spin_bdd hZ r) 0).trans h)
    have ht (ω : Field 2) : (turn 0).act ω = ω := Move.act_refl (fun x => by
      rw [turn_point]
      ext k
      fin_cases k <;> simp) ω
    simp only [spin, ht]
  · have h := hs.cross_nonneg (hZ.half (half_pos hr))
    rw [show (0 : Point 2) = ![0, 0, 0] by ext k; fin_cases k <;> rfl,
      hs.cross_shift hZ.measurable hZ.measurable, zero_add, mul_div_cancel₀ r two_ne_zero] at h
    exact h

/-- A thin reading is orthogonal to the readings of a half space at a
positive distance from the axis. -/
theorem Setting.thin_half (hs : Setting μ M W) (hZ : Thin μ R Z) (hr : 0 < s)
    (hF : Measurable[info {x | x 0 < -s}] F) (hf : MemLp F 2 μ.toMeasure) :
    ∫ ω, F ω * Z ω ∂μ.toMeasure = 0 := by
  have hr' := half_pos hr
  let G (ω : Field 2) := F ((shift ![-(s / 2), 0, 0]).act ((mirror 0).act ω))
  have hm := hF.mono (info_le _) le_rfl
  have hG : Half μ 0 G := by
    refine ⟨?_, (hf.comp_measurePreserving (hs.preserving _)).comp_measurePreserving
      (hs.preserving (mirror 0))⟩
    refine Move.act_local (U := {x | x 0 < -(s / 2)}) (Move.act_local hF fun x hx => ?_)
      fun x hx => ?_
    · rw [shift_point] at hx
      have h : x 0 + -(s / 2) < -s := hx
      change x 0 < -(s / 2)
      linarith only [h]
    · change (mirror 0).point x 0 < -(s / 2) at hx
      rw [mirror_point, ite_eq_left rfl] at hx
      change 0 < x 0
      linarith only [hx, hr]
  have hz : cross μ 0 (fun ω => Z ((shift ![-(s / 2), 0, 0]).act ω))
      (fun ω => Z ((shift ![-(s / 2), 0, 0]).act ω)) 0 = 0 := by
    rw [show (0 : Point 2) = ![0, 0, 0] by ext k; fin_cases k <;> rfl,
      hs.cross_shift hZ.measurable hZ.measurable, zero_add, mul_div_cancel₀ s two_ne_zero]
    exact hs.thin_zero hZ hr
  have h := hs.cross_zero hG (hZ.half hr') hz
  rw [← hs.invariant (F := fun ω => F ω * Z ω) (shift ![-(s / 2), 0, 0])
    (hm.mul hZ.measurable)]
  refine Eq.trans ?_ h
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have h₁ : (mirror 0).act ((mirror 0).act ω) = ω :=
    (Move.act_act (k := shift 0) (fun x => by
      ext k
      rw [mirror_point, mirror_point, shift_point, add_zero]
      by_cases hk : k = 0 <;> simp [hk]) ω).trans
      (Move.act_refl (fun x => by rw [shift_point, add_zero]) ω)
  have h₂ : (shift (-0)).act ω = ω := Move.act_refl (fun x => by
    rw [shift_point, neg_zero, add_zero]) ω
  change F _ * Z _ = F ((shift ![-(s / 2), 0, 0]).act ((mirror 0).act ((mirror 0).act ω))) *
    Z ((shift ![-(s / 2), 0, 0]).act ((shift (-0)).act ω))
  rw [h₁, h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ
end
