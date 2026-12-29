module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Pair
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Critical Filter MeasureTheory Stress QFTInfra.Foundation
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Annulus.Symmetry.Physical.Translation (shift)
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (flow)
open Thermal.Bond.Single (reciprocalScale)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Letter.Packet.Field.Radial.System Q Δ)
    {r R t : Spacing}
local notation "G" => magneticExtension (normalizedKernel Q)
open Letter.Packet.Field.Radial
open Stress.Fusion.Odd.Layer (normalized)
open Uniqueness.Rank.Radial.Wall.Read (space)
local notation "move" => Annulus.Symmetry.Physical.Translation.shift s

/-- At distance at least k, use an aperture k/3 for each
endpoint. The constants in the estimate do not depend on direction. -/
theorem decay (F : interior Q 0 r)
    (hv : Tendsto (fun t => normalized G Δ t (inward s 0 r F)) (𝓝[>] 0) (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x y : Point 2, (k:ℝ) ≤ Critical.Interaction.radius (x-y) →
      |⟪move x F.val,move y F.val⟫| * (k:ℝ) ^ (2*Δ) ≤ ε := by
  let a := 3*r.val
  have ha : 0 < a := mul_pos (by norm_num) r.property
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < (k:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  have ht : Tendsto (fun k : ℕ => a / (k:ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat a,
      hpos.mono fun _ hk => div_pos ha hk⟩
  have hb := (((hv.comp ht).norm.const_mul (a^Δ)).pow 2)
  rw [norm_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)] at hb
  filter_upwards [hpos,ht.eventually Stress.Fusion.Odd.Layer.eventually_unit,
    hb.eventually_le_const he] with k hk h₁ h₂ x y hxy

  let t : Spacing := ⟨a / (k:ℝ),div_pos ha hk⟩
  have h₃ : 2*r.val < Critical.Interaction.radius (x-y)*t.val := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hxy t.property.le)
    change _ < k * (a / (k:ℝ))
    rw [mul_div_cancel₀ _ hk.ne']
    exact mul_lt_mul_of_pos_right (by norm_num) r.property
  have h₄ : (k:ℝ)^Δ = a^Δ * (t.val^Δ)⁻¹ := by
    change _ = _ * ((a / (k:ℝ))^Δ)⁻¹
    rw [Real.div_rpow ha.le hk.le,inv_div,mul_div_cancel₀ _ (Real.rpow_pos_of_pos ha _).ne']
  apply (mul_le_mul_of_nonneg_right (pair s F (t := t) h₁.2 h₃)
    (Real.rpow_nonneg hk.le (2*Δ))).trans
  apply le_trans _ h₂
  change _ ≤ (a^Δ * ‖normalized G Δ t.val (inward s 0 r F)‖) ^ 2
  rw [two_mul,Real.rpow_add hk,← sq,← mul_pow,normalized,smul_apply,
    norm_smul_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg t.property.le _)),h₄]
  apply le_of_eq
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
