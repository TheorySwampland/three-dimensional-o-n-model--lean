module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Path

/-!
# Differentiating a common translation on both sides of the sphere

The interior point moves towards the negative coordinate direction.
The inverse of the reflected point undergoes a special conformal
motion. The scalar multiplier compensates its changing radius.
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

open Multipole.Jet (Section Good)
open Tower.Charge (Realization)
open Tower.Charge.Chart (value)
local notation "p₀" => basis 2
local notation "e₂" => (axis (d := 2) 2)

variable [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {v w : Point 2} (F : Realization P Δ B)

open Insertion.Radial (pole factor factor_zero factor_deriv inv_twice inv_radius)
open WardFlux (specialField)

def line (v : Point 2) (i : Fin 3) (r : ℝ) := v - r • axis i

def curve (w : Point 2) (i : Fin 3) (r : ℝ) := inversion (pole w i r)

theorem line_zero (v : Point 2) (i : Fin 3) : line v i 0 = v := by simp [line]

theorem curve_zero (w : Point 2) (i : Fin 3) : curve w i 0 = w := by
  simp [curve,inv_twice]

theorem line_deriv (v : Point 2) (i : Fin 3) :
    HasDerivAt (line v i) (-(axis i)) 0 := by
  unfold line
  simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_sub v)

theorem curve_deriv (hw : Good w) (i : Fin 3) :
    HasDerivAt (curve w i) (specialField w i) 0 := by
  have h : Insertion.Radial.Good (fun _ : Fin 1 => w) :=
    ⟨Function.injective_of_subsingleton _,fun _ => hw.1,fun _ => hw.2⟩
  exact hasDerivAt_pi.mp (Insertion.Radial.twist_deriv h i) 0

theorem path_good (hv : Good v) (hw : Good w) (i : Fin 3) :
    ∀ᶠ r in 𝓝 (0:ℝ), Good (line v i r) ∧ Good (curve w i r) := by
  have hl := (line_deriv v i).continuousAt.tendsto
  have hc := (curve_deriv hw i).continuousAt.tendsto
  rw [line_zero] at hl
  rw [curve_zero] at hc
  exact (hl.eventually hv.near).and (hc.eventually hw.near)

theorem factor_cancel (Δ : ℝ) (hw : Good w) (i : Fin 3) {r : ℝ}
    (hr : Good (curve w i r)) :
    factor Δ w i r * radius (curve w i r) ^ (-2*Δ) = radius w ^ (-2*Δ) := by
  have he : inversion (curve w i r) = pole w i r := inv_twice _
  have h₁ := Geometry.radius_pos hw.1
  have h₂ := Geometry.radius_pos hr.1
  rw [factor,← he,inv_radius hr.1,Real.inv_rpow h₂.le,neg_mul,
    Real.rpow_neg h₁.le]
  have h := (Real.rpow_pos_of_pos h₂ (-(2*Δ))).ne'
  field_simp

theorem point_sub (x : Point 2) (i : Fin 3) (r : ℝ) :
    point (x - r • axis i) = point x + -r • basis i := by
  apply Tower.point.injective
  rw [map_add,map_smul,Tower.point_axis,to_axis,to_axis,neg_smul,sub_eq_add_neg]

theorem path_translate (v w : Point 2) (i : Fin 3) (r : ℝ) :
    ![point (line v i r),point (inversion (curve w i r))] =
      Motion.translated ![point v,point (inversion w)] (-r • basis i) := by
  funext j
  fin_cases j
  · exact point_sub v i r
  · rw [curve,inv_twice]
    exact point_sub _ i r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical
end
