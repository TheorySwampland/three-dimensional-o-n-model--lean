module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Sample
import Mathlib.Tactic.Ring

/-! # Centered differences of the special conformal velocity

The axial and solenoidal contributions cancel against each symmetric
traceless tensor at the same lattice point. The affine coordinate term
allows reuse of the exact radial product rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical QFTInfra.Foundation
open Selection.Observation.Estimate
open Discrete
open Ward.Detector (point)
open Trace
open Trace.Motion (special)
open Trace.Source (sampled sampled_delta slope_axial)

variable (a : Spacing) (v : Fin 3 → Site → ℝ)

def correction (j : Fin 3) (z : Site) :=
  a.val * (z j : ℝ) - special.field (point a z) j + v j z

theorem radial_correction (j : Fin 3) (z : Site) :
    radial a (correction a v) j z = special.field (point a z) j - v j z := by
  rw [radial,correction]
  ring

theorem diff_sampled (f : Point 2 → Point 2) (i j : Fin 3) (z : Site) :
    diff a i (sampled a f j) z = Motion.slope f a.val (point a z) i j := by
  change (a.val⁻¹ / 2) * Difference.delta i (sampled a f j) z = _
  rw [sampled_delta]
  have ha : 0 < a.val := a.property
  change _ * (2 * a.val * Motion.slope f a.val (point a z) i j) = _
  field_simp

theorem contraction_field (m : Motion) (p : Point 2)
    {T : Fin 3 → Fin 3 → ℝ} (hs : ∀ i j, T i j = T j i) (ht : ∑ i, T i i = 0) :
    ∑ j, ∑ i, Motion.slope m.field a.val p i j * T i j = 0 := by
  have h (i j : Fin 3) :
      Motion.slope m.field a.val p i j * T i j =
        T i j * Motion.slope m.shear a.val p i j +
        T i j * Motion.slope m.axial a.val p i j := by
    simp only [Motion.slope,Motion.shear,Pi.sub_apply]
    ring
  rw [Finset.sum_comm]
  simp only [h,Finset.sum_add_distrib,m.contraction a.property.ne' p hs ht]
  simp [slope_axial a.property.ne',Fin.sum_univ_three]
  ring

theorem diff_correction (i j : Fin 3) (z : Site) :
    diff a i (correction a v j) z =
      (if i = j then 1 else 0) - Motion.slope special.field a.val (point a z) i j +
        diff a i (v j) z := by
  rw [← diff_coord a i j z, ← diff_sampled]
  have he : (fun y => special.field (point a y) j) = sampled a special.field j := rfl
  simp only [diff,correction,← he]
  ring

theorem contraction_correction (z : Site)
    {T : Fin 3 → Fin 3 → ℝ} (hs : ∀ i j, T i j = T j i) (ht : ∑ i, T i i = 0) :
    ∑ j, ∑ i, diff a i (correction a v j) z * T i j =
      ∑ j, ∑ i, diff a i (v j) z * T i j := by
  simp only [diff_correction,add_mul,sub_mul,ite_mul,one_mul,zero_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [contraction_field a special _ hs ht]
  simp [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
