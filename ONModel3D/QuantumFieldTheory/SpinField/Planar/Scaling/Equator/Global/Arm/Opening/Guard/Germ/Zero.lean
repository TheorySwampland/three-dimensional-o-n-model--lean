module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Whole
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Density
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A thin reading is zero

The conditional mean of a thin reading given the two open sides of a plane is
zero. The field has no further information, so the thin reading is orthogonal
to every local reading, including itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ

open Critical MeasureTheory Filter QFTInfra.Foundation
open Recovery.Strong.Magnetic (info info_le info_mono)
open Recovery.Strong.Exterior (Cylinder dense)
open QFTInfra.WightmanAxiom (JointDistribution)
open scoped Topology

variable {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {X Z : Field 2 → ℝ} {R : ℝ}

/-- The information of the two open sides of the plane. -/
local notation "𝓢" => info (side 1) ⊔ info (closure (side 1))ᶜ

private theorem cylinder_zero (hs : Setting μ M W) (hZ : Thin μ R Z)
    (hX : Cylinder Set.univ X) : ∫ ω, Z ω * X ω ∂μ.toMeasure = 0 := by
  obtain ⟨Y, hY, he⟩ := hs.plane X hX
  have hm : 𝓢 ≤ borel (Field 2) := sup_le (info_le _) (info_le _)
  have hi : Integrable Z μ.toMeasure :=
    Integrable.of_bound hZ.measurable.aestronglyMeasurable 1 (.of_forall hZ.bound)
  have hy : MemLp Y 2 μ.toMeasure := (hX.memLp μ.toMeasure).ae_eq he
  have hzy : Integrable (Z * Y) μ.toMeasure :=
    (MemLp.of_bound (p := 2) hZ.measurable.aestronglyMeasurable 1
      (.of_forall hZ.bound)).integrable_mul hy
  have hc : (0 : Field 2 → ℝ) =ᵐ[μ.toMeasure] μ.toMeasure[Z | 𝓢] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hi
      (fun _ _ _ => integrableOn_zero) (fun s hs' _ => ?_) aestronglyMeasurable_zero
    rw [hs.side_zero hZ hs']
    simp
  have hp := condExp_mul_of_stronglyMeasurable_right (m := 𝓢) (μ := μ.toMeasure)
    (f := Z) (g := Y) hY.stronglyMeasurable hzy hi
  refine (integral_congr_ae (he.mono fun ω h => congrArg (Z ω * ·) h)).trans ?_
  refine (integral_condExp hm (f := Z * Y)).symm.trans ?_
  refine (integral_congr_ae (hp.trans (hc.mono fun ω h => ?_))).trans (integral_zero _ _)
  rw [Pi.mul_apply, ← h, Pi.zero_apply, zero_mul]

/-- The germ of a line segment on the axis is trivial. -/
theorem Setting.thin_ae_zero (hs : Setting μ M W) (hZ : Thin μ R Z) : Z =ᵐ[μ.toMeasure] 0 := by
  have hz : MemLp Z 2 μ.toMeasure :=
    .of_bound hZ.measurable.aestronglyMeasurable 1 (.of_forall hZ.bound)
  have hsq : ∫ ω, Z ω ^ 2 ∂μ.toMeasure = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (integral_nonneg fun _ => sq_nonneg _)
    obtain ⟨X, hX, hx⟩ := dense μ ((hZ.seen 1 one_pos).mono
      (info_mono (Set.subset_univ _)) le_rfl) hz hε
    have hxm := hX.memLp μ.toMeasure
    have hi : Integrable (fun ω => Z ω * X ω) μ.toMeasure := hz.integrable_mul hxm
    have h₁ : ∫ ω, (Z ω - X ω) ^ 2 ∂μ.toMeasure =
        ∫ ω, Z ω ^ 2 ∂μ.toMeasure - 2 * ∫ ω, Z ω * X ω ∂μ.toMeasure +
          ∫ ω, X ω ^ 2 ∂μ.toMeasure := by
      rw [← integral_const_mul, ← integral_sub hz.integrable_sq (hi.const_mul 2),
        ← integral_add (show Integrable (fun ω => Z ω ^ 2 - 2 * (Z ω * X ω)) μ.toMeasure from
          hz.integrable_sq.sub (hi.const_mul 2)) hxm.integrable_sq]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      change (Z ω - X ω) ^ 2 = Z ω ^ 2 - 2 * (Z ω * X ω) + X ω ^ 2
      ring
    rw [cylinder_zero hs hZ hX, mul_zero, sub_zero] at h₁
    have h₂ : 0 ≤ ∫ ω, X ω ^ 2 ∂μ.toMeasure := integral_nonneg fun _ => sq_nonneg _
    linarith only [h₁, h₂, hx]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hz.integrable_sq).mp
    hsq] with ω h
  exact sq_eq_zero_iff.mp h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ
end
