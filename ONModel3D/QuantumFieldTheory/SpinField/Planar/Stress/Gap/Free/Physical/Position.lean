module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Frechet

/-! # Smooth coordinates of the inner and outer words -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {θ : ι → ι} {Δ B : ℝ} {k m : ℕ}

open Multipole.Jet (Section Good)
open Tower.Charge (Realization)
open Tower.Charge.Chart (value)
local notation "p₀" => basis 2
local notation "e₂" => (axis (d := 2) 2)

variable [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {v w : Point 2} (F : Realization P Δ B)

open Motion (fromChart)

theorem center_injective : Function.Injective center :=
  Tower.point.injective.comp ((Motion.from_injective _).comp point_injective)

theorem center_zero : center 0 = 0 := by
  change Tower.point (fromChart p₀ 0) = 0
  rw [Motion.from_zero (Tier.basis_unit 2),map_zero]

theorem center_ne_zero (hv : v ≠ 0) : center v ≠ 0 :=
  fun h => hv (center_injective (h.trans center_zero.symm))

theorem center_ne_axis (hv : point v ≠ -p₀) : center v ≠ e₂ := by
  intro h
  rw [center,← Tower.point_axis] at h
  exact hv (Motion.from_injective _ ((Tower.point.injective h).trans (Motion.from_pole _).symm))

theorem smooth_point : ContDiff ℝ ∞ point :=
  Tower.point.symm.toContinuousLinearMap.contDiff

theorem smooth_den : ContDiff ℝ ∞ den :=
  (smooth_point.add contDiff_const).norm_sq ℝ

theorem smooth_scale (Δ : ℝ) (hv : point v ≠ -p₀) : ContDiffAt ℝ ∞ (scale Δ) v := by
  rw [show scale Δ = fun w => den w ^ (-Δ) from
    funext fun w => Tower.Charge.Chart.norm_weight (point w) Δ]
  exact smooth_den.contDiffAt.rpow_const_of_ne (den_pos hv).ne'

theorem scale_pos (Δ : ℝ) (hv : point v ≠ -p₀) : 0 < scale Δ v :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr fun h => hv (eq_neg_of_add_eq_zero_left h)) _

theorem smooth_center (hv : point v ≠ -p₀) : ContDiffAt ℝ ∞ center v := by
  rw [show center = fun w => e₂ + (den w)⁻¹ • (Tower.Motion.coord 2).loc (w + e₂) from
    funext center_formula]
  exact contDiffAt_const.add ((smooth_den.contDiffAt.inv (den_pos hv).ne').smul
    ((Tower.Motion.coord 2).loc.toContinuousLinearMap.contDiff.contDiffAt.comp _
      (contDiffAt_id.add contDiffAt_const)))

def pairRow (c : Fin 2) (x : P.carrier) (hv : Good v) : Row F.Label where
  count := 2
  letter := ![F.point x,F.spin c]
  center := ![0,center v]
  distinct := Matrix.injective_pair_iff_ne.mpr (center_ne_zero hv.1).symm
  below := by
    intro i
    fin_cases i
    · change (0:ℝ) < 1/2
      norm_num
    exact below hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical
end
