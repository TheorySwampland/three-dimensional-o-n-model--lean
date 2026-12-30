module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Path

/-! The reciprocal and the reference root are characterized without
convergence assumptions. Centering ensures the chosen branches remain
the same on every formal arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset Meet Residue Residue.Restriction
open WordJet PowerSeries Arm
open Selection.Path.Series

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {v : FormalMultilinearSeries ℝ ℝ X} {p q : X → Direction}
    {I : Type*} {s : Finset I} {u : I → X → Direction}

theorem path_sum (hv : v 0 = 0) (hu : ∀ i ∈ s, Graded (u i)) :
    path v (fun x => ∑ i ∈ s, u i x) = ∑ i ∈ s, path v (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,path_zero hv]
  | @insert i s hi ih =>
    have ht (j) (hj : j ∈ s) := hu j (mem_insert_of_mem hj)
    simp only [sum_insert hi]
    rw [path_add hv (hu i (mem_insert_self _ _)) (Graded.sum ht),ih ht]

theorem path_prod (hv : v 0 = 0) (hu : ∀ i ∈ s, Graded (u i)) :
    path v (fun x => ∏ i ∈ s, u i x) = ∏ i ∈ s, path v (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,path_one hv]
  | @insert i s hi ih =>
    have ht (j) (hj : j ∈ s) := hu j (mem_insert_of_mem hj)
    simp only [prod_insert hi]
    rw [path_mul hv (hu i (mem_insert_self _ _)) (Graded.prod ht),ih ht]

theorem path_inv (hv : v 0 = 0) (hp : Graded p) :
    path v (fun x => (p x)⁻¹) = (path v p)⁻¹ := by
  have h₀ : constantCoeff (path v p) = constantCoeff (p 0) := by
    rw [← coeff_zero_eq_constantCoeff_apply,path_mass hp,coeff_zero_eq_constantCoeff_apply]
  by_cases h : constantCoeff (p 0) = 0
  · have he (x) := PowerSeries.inv_eq_zero.mpr ((hp.fixed x).trans h)
    simp only [he,path_zero hv,PowerSeries.inv_eq_zero.mpr (h₀.trans h)]
  have he (x) : (p x)⁻¹ * p x = 1 := PowerSeries.inv_mul_cancel _
    (fun hx => h ((hp.fixed x).symm.trans hx))
  symm
  apply (PowerSeries.inv_eq_iff_mul_eq_one (show constantCoeff (path v p) ≠ 0 from h₀ ▸ h)).mpr
  rw [← path_mul hv hp.inv hp]
  simp only [he,path_one hv]

theorem path_root (hv : v 0 = 0) (hp : Graded p) (h : ∀ x, coeff 0 (p x) = 1) :
    path v (fun x => referenceRoot (p x)) = referenceRoot (path v p) := by
  have hu := hp.root h
  refine referenceRoot_unique ((path_mass hp).trans (h 0))
    ((path_mass hu).trans (referenceRoot_unit (h 0))) ?_
  rw [← path_mul hv hu hu]
  exact congrArg (path v) (funext fun x => referenceRoot_square (h x))

def leg (u : X → Input) (v : FormalMultilinearSeries ℝ ℝ X) :=
  (path v (fun x => (u x).density) * referenceRoot (path v (fun x => (u x).pair)))⁻¹ *
    path v (fun x => (u x).marked)

theorem path_leg (hv : v 0 = 0) (w : X → Input)
    (hd : Graded (fun x => (w x).density)) (hu : Graded (fun x => (w x).pair))
    (hn : Graded (fun x => (w x).marked)) :
    path v (fun x => (w x).forecast.f) = leg w v := by
  have hr := hu.root (fun x => (w x).pair_zero)
  simp only [Input.forecast,leg,path_mul hv (hd.mul hr).inv hn,path_inv hv (hd.mul hr),
    path_mul hv hd hr,path_root hv hu (fun x => (w x).pair_zero)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
