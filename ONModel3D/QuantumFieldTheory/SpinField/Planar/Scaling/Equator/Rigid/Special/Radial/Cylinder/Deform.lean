module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Shape
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! The two swept slabs have zero charge separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder

open Filter Set MeasureTheory
open scoped Topology ContDiff

open QFTInfra.Foundation QFTInfra.CFT
open Planar.Stress (Tensor)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge density enlarge Decays)

open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
  (density_continuous density_support)

variable {T : Point 2 → Tensor} {V : Point 2 → Point 2} {O : Set (Point 2)}
    {f g : Point 2 → ℝ} {s q d : ℝ}

theorem integrable_density (hv : Continuous V)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ht : ∀ y ∈ tsupport (fderiv ℝ f), ContinuousAt T y) :
    Integrable (density T V f) :=
  (density_continuous hf hv ht).integrable_of_hasCompactSupport
    ((hc.fderiv ℝ).isCompact.of_isClosed_subset (isClosed_tsupport _) (density_support _ _ _))

theorem Flat.integrable (h : Flat T V O) (hv : Continuous V)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (he : ∀ y ∈ tsupport f, y ∈ O) :
    Integrable (density T V f) :=
  integrable_density hv hf hc fun y hy =>
    h.continuous y (he y (tsupport_fderiv_subset ℝ hy))

theorem charge_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hi : Integrable (density T V f)) (hj : Integrable (density T V g)) :
    Integrable (density T V (f - g)) ∧ charge T V (f - g) = charge T V f - charge T V g := by
  have he : density T V (f - g) = fun y => density T V f y - density T V g y := by
    funext y
    have h := ((hf.differentiable (by simp) y).hasFDerivAt.sub
      (hg.differentiable (by simp) y).hasFDerivAt).fderiv
    change fderiv ℝ (f - g) y = _ at h
    simp only [density,h,sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [charge,charge,charge,he,integral_sub hi hj]
  exact ⟨hi.sub hj, rfl⟩

theorem add_zero_charge (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hi : Integrable (density T V g)) (hj : Integrable (density T V f))
    (hz : charge T V f = 0) :
    Integrable (density T V (g + f)) ∧ charge T V (g + f) = charge T V g := by
  have he : density T V (g + f) = fun y => density T V g y + density T V f y := by
    funext y
    have h := ((hg.differentiable (by simp) y).hasFDerivAt.add
      (hf.differentiable (by simp) y).hasFDerivAt).fderiv
    change fderiv ℝ (g + f) y = _ at h
    simp only [density,h,add_apply,add_mul,Finset.sum_add_distrib]
  rw [charge,he,integral_add hi hj]
  exact ⟨hi.add hj, by change charge T V g + charge T V f = charge T V g; rw [hz,add_zero]⟩

private theorem upper_swept (s q : ℝ) (hd : 0 < d) :
    tsupport (panel s q (swept d)) ⊆ upper s d := by
  let U := {y : Point 2 | y 2 - s ∈ Icc (3*d/4) (9*d/8)}
  have hc : IsClosed U := isClosed_Icc.preimage (((continuous_apply 2) : Continuous (fun y : Point 2 => y 2)).sub continuous_const)
  have hsub : tsupport (panel s q (swept d)) ⊆ U := by
    refine closure_minimal (fun y hy => change_active hd ?_) hc
    exact fun h => hy (by rw [panel,h,mul_zero])
  intro y hy
  obtain ⟨a,b⟩ := hsub hy
  exact ⟨by linarith,by linarith⟩

private theorem lower_swept (s q : ℝ) (hd : 0 < d) :
    tsupport (panel s q (fun t => swept d (-t))) ⊆ lower s d := by
  let U := {y : Point 2 | -(y 2 - s) ∈ Icc (3*d/4) (9*d/8)}
  have hc : IsClosed U := isClosed_Icc.preimage (((continuous_apply 2) : Continuous (fun y : Point 2 => y 2)).sub continuous_const).neg
  have hsub : tsupport (panel s q (fun t => swept d (-t))) ⊆ U := by
    refine closure_minimal (fun y hy => change_active hd ?_) hc
    exact fun h => hy (by simp only [panel,h,mul_zero])
  intro y hy
  obtain ⟨a,b⟩ := hsub hy
  exact ⟨by linarith,by linarith⟩

theorem shrink (hd : 0 < d) (hq : 0 < q) (hv : Continuous V)
    (hu : Flat T V (upper s d)) (hl : Flat T V (lower s d))
    (hi : Integrable (density T V (χ s q d))) :
    Integrable (density T V (χ s q (3*d/4))) ∧
      charge T V (χ s q (3*d/4)) = charge T V (χ s q d) := by
  let u := panel s q (swept d)
  let l := panel s q (fun t => swept d (-t))
  have h : χ s q (3*d/4) = χ s q d + u + l := by
    funext y
    simp only [χ,panel,height,u,l,swept,Pi.add_apply]
    ring
  have us : ContDiff ℝ ∞ u := panel_smooth s q (change_smooth hd)
  have ls : ContDiff ℝ ∞ l := panel_smooth s q ((change_smooth hd).comp contDiff_neg)
  have uc : HasCompactSupport u := panel_compact s hq (a := 2*d) fun _ => change_zero hd
  have lc : HasCompactSupport l := panel_compact s hq (a := 2*d) fun t ht =>
    change_zero hd (by rwa [abs_neg])
  have ub : ∀ y ∈ tsupport u, y ∈ upper s d := fun _ hy => upper_swept s q hd hy
  have lb : ∀ y ∈ tsupport l, y ∈ lower s d := fun _ hy => lower_swept s q hd hy
  have hu' := add_zero_charge (smooth s q hd) us hi (hu.integrable hv us uc ub) (hu.zero us uc ub)
  have hl' := add_zero_charge ((smooth s q hd).add us) ls hu'.1 (hl.integrable hv ls lc lb)
    (hl.zero ls lc lb)
  rw [h]
  exact ⟨hl'.1,hl'.2.trans hu'.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder
end
