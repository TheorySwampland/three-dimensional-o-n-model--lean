module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Inversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Chart

/-!
# The unit ball and the third lattice mirror

The inverse magnetic chart exchanges unit-sphere inversion with
reflection across the plane of height one half. The powers in the
two-point Gram entry transform by the same change of variables.
-/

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

open Multipole.Jet (Good)
open Insertion.Radial (inv_radius)
open Gap.Free.Motion (fromChart)
local notation "p₀" => basis 2
local notation "e₂" => (axis (d := 2) 2)

variable {x y : Point 2}

theorem norm_point (x : Point 2) : ‖point x‖ = radius x := by
  simp only [point,EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs]
  rfl

theorem point_axis : point e₂ = p₀ := by
  apply Tower.point.injective
  rw [Tower.point_axis]
  rfl

theorem to_axis (x : Point 2) : Tower.point (point x) = x := rfl

def center (x : Point 2) : Point 2 := Tower.point (fromChart p₀ (point x))

def scale (Δ : ℝ) (x : Point 2) := ‖point x+p₀‖ ^ (-2*Δ)

def den (x : Point 2) := ‖point x+p₀‖ ^ 2

theorem den_formula (x : Point 2) : den x = radius x ^ 2 + 2*x 2 + 1 := by
  rw [den,norm_add_sq_real,norm_point,Tier.basis_unit,real_inner_comm]
  have he : ⟪p₀,point x⟫_ℝ = x 2 := by
    rw [Tier.basis,EuclideanSpace.inner_single_left,map_one,one_mul]
    rfl
  rw [he]
  ring

theorem den_pos (h : point x ≠ -p₀) : 0 < den x :=
  pow_pos (norm_pos_iff.mpr (fun he => h (eq_neg_of_add_eq_zero_left he))) _

theorem center_formula (x : Point 2) :
    center x = e₂ + (den x)⁻¹ • (Tower.Motion.coord 2).loc (x + e₂) := by
  rw [center,Tower.Charge.Chart.from_formula,map_sub,map_smul,Tower.point_axis,
    ← show Tower.point (point x + p₀) = x + e₂ by rw [map_add,to_axis,Tower.point_axis],
    Tower.planeMotion_axis,map_neg,smul_neg,← sub_eq_add_neg]
  rfl

theorem center_last (x : Point 2) : center x 2 = 1 - (x 2 + 1) / den x := by
  rw [center_formula]
  simp [Tower.Motion.apply_loc,Tower.Motion.coord,direction,axis,div_eq_mul_inv]
  ring

theorem center_other (x : Point 2) {i : Fin 3} (hi : i ≠ 2) :
    center x i = x i / den x := by
  simp [center_formula,Tower.Motion.apply_loc,Tower.Motion.coord,direction,axis,
    div_eq_mul_inv,hi,mul_comm]

theorem inner_pole (hx : Good x) : point x ≠ -p₀ := by
  intro he
  have hh := hx.2
  rw [← norm_point,he,norm_neg,Tier.basis_unit] at hh
  exact lt_irrefl _ hh

theorem outer_pole (hx : 1 < radius x) : point x ≠ -p₀ := by
  intro he
  rw [← norm_point,he,norm_neg,Tier.basis_unit] at hx
  exact lt_irrefl _ hx

theorem below (hx : Good x) : center x 2 < 1/2 := by
  have h := den_pos (inner_pole hx)
  rw [center_last,sub_lt_comm,lt_div_iff₀ h,den_formula]
  nlinarith only [hx.2,show 0 ≤ radius x from Real.sqrt_nonneg _]

theorem above (hx : 1 < radius x) : 1/2 < center x 2 := by
  have h := den_pos (outer_pole hx)
  rw [center_last,lt_sub_comm,div_lt_iff₀ h,den_formula]
  nlinarith only [hx]


theorem inversion_outer (hx : Good x) : 1 < radius (inversion x) := by
  rw [inv_radius hx.1]
  exact (one_lt_inv₀ (Geometry.radius_pos hx.1)).mpr hx.2

theorem den_inversion (hx : Good x) : den (inversion x) = den x / radius x ^ 2 := by
  have hp := (Geometry.radius_pos hx.1).ne'
  rw [den_formula,den_formula,inv_radius hx.1]
  change (radius x)⁻¹ ^ 2 + 2 * ((radius x ^ 2)⁻¹ * x 2) + 1 = _
  field_simp
  ring

theorem center_inversion (hx : Good x) : center (inversion x) = flip (center x) := by
  have hp := (Geometry.radius_pos hx.1).ne'
  have hd := (den_pos (inner_pole hx)).ne'
  have he (i) : inversion x i = (radius x ^ 2)⁻¹ * x i := rfl
  funext i
  by_cases h : i = 2
  · subst i
    rw [flip_last,center_last,center_last,den_inversion hx,he]
    field_simp
    rw [den_formula]
    ring
  rw [flip,Function.update_of_ne h,center_other _ h,center_other _ h,den_inversion hx,he]
  field_simp

theorem scale_inversion (hx : Good x) (Δ : ℝ) :
    radius x ^ (-2*Δ) * scale Δ (inversion x) = scale Δ x := by
  have hw (u) : scale Δ u = den u ^ (-Δ) :=
    Tower.Charge.Chart.norm_weight (point u) Δ
  rw [hw,hw,den_inversion hx,Real.div_rpow (den_pos (inner_pole hx)).le (sq_nonneg _),
    show -2*Δ = 2*(-Δ) by ring, Real.rpow_mul (Geometry.radius_pos hx.1).le]
  norm_num
  have hr := Geometry.radius_pos hx.1
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical
end
