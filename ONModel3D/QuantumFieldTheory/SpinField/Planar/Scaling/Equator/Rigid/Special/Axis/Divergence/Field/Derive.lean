module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Form
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The derivative of an orbit is a fixed bounded operator applied to an
earlier value. Hence limits of orbits may be differentiated. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Filter QFTInfra.Foundation
open Radial (Plane upper Orbit Shifts)
open Local (cool cool_add)
open Probe (Clock)
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E}

/-- The operator which moves an orbit. -/
private def mover (C : ℂ → E →L[ℂ] E) (V : Plane → E →L[ℂ] E) (x : Point 2) : E →L[ℂ] E :=
  V (unpoint x).2 * cool C (x 0)

private theorem mover_smooth (h : Clock C Ω) (hV : Shifts C V) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (mover C V) (Pi.single 0 s) := by
  let d := s/4
  have hd : 0 < d := by unfold d; positivity
  let P (x : Point 2) := (V (EuclideanSpace.single 0 (x 2)) * cool C d) *
    ((V (EuclideanSpace.single 1 (x 1)) * cool C d) * cool C (x 0-2*d))
  have h₀ : ContDiffAt ℝ ∞ P (Pi.single 0 s) := by
    have e₁ : ContDiff ℝ ∞ fun x : Point 2 => V (EuclideanSpace.single 0 (x 2)) * cool C d :=
      (hV.smooth 0 d hd).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff
    have e₂ : ContDiff ℝ ∞ fun x : Point 2 => V (EuclideanSpace.single 1 (x 1)) * cool C d :=
      (hV.smooth 1 d hd).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff
    have e₃ : ContDiffAt ℝ ∞ (fun x : Point 2 => cool C (x 0-2*d)) (Pi.single 0 s) := by
      have hp : 0 < (Pi.single 0 s : Point 2) 0 - 2*d := by
        rw [Pi.single_eq_same]
        unfold d
        linarith only [hs]
      exact ContDiffAt.comp (g := fun r : ℝ => cool C r) (f := fun x : Point 2 => x 0-2*d) (Pi.single 0 s)
        ((Radial.cool_smooth h).contDiffAt (Ioi_mem_nhds hp))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff.sub contDiff_const).contDiffAt
    exact e₁.contDiffAt.mul (e₂.contDiffAt.mul e₃)
  refine (h₀.differentiableAt (by simp)).congr_of_eventuallyEq ?_
  have ho : ∀ᶠ x : Point 2 in 𝓝 (Pi.single 0 s), 2*d < x 0 := by
    refine (continuous_apply (0 : Fin 3)).continuousAt.tendsto.eventually_const_lt ?_
    rw [Pi.single_eq_same]
    unfold d
    linarith only [hs]
  filter_upwards [ho] with x hx
  have hy : (unpoint x).2 = EuclideanSpace.single 0 (x 2) + EuclideanSpace.single 1 (x 1) := by
    ext i
    fin_cases i <;> simp [unpoint]
  have hc : cool C (x 0) = cool C d * (cool C d * cool C (x 0-2*d)) := by
    rw [← cool_add h hd.le (by linarith only [hx]),← cool_add h hd.le (by linarith only [hx,hd])]
    congr 1
    ring
  have hcomm : Commute (V (EuclideanSpace.single 1 (x 1))) (cool C d) := hV.clock _ (by simpa using hd.le)
  rw [mover,hy,hV.add,hc]
  simp only [P,mul_assoc]
  rw [← mul_assoc (V (EuclideanSpace.single 1 (x 1))) (cool C d),hcomm.eq]
  simp only [mul_assoc]

/-- The derivative of an orbit at a later time through one operator. -/
theorem orbit_derivative (h : Clock C Ω) (hV : Shifts C V) {s : ℝ} (hs : 0 < s) (a : Fin 3) :
    ∃ L : E →L[ℂ] E, ∀ f : Point 2 → E, Orbit C V (fun q => f (point q)) → ∀ x : Point 2, 0 < x 0 →
      fderiv ℝ f (Pi.single 0 s + x) (Pi.single a 1) = L (f x) := by
  have hm := (mover_smooth h hV hs).hasFDerivAt
  refine ⟨fderiv ℝ (mover C V) (Pi.single 0 s) (Pi.single a 1),fun f hf x hx => ?_⟩
  have he : (fun y : Point 2 => f (y + x)) =ᶠ[𝓝 (Pi.single 0 s)] fun y => mover C V y (f x) := by
    have ho : ∀ᶠ y : Point 2 in 𝓝 (Pi.single 0 s), 0 < y 0 := by
      refine (continuous_apply (0 : Fin 3)).continuousAt.tendsto.eventually_const_lt ?_
      rwa [Pi.single_eq_same]
    filter_upwards [ho] with y hy
    have h₁ := hf.moves (unpoint x) hx (y 0) hy.le (unpoint y).2
    have h₂ : point ((unpoint x).1+y 0,(unpoint x).2+(unpoint y).2) = y + x := by
      funext i
      rw [Pi.add_apply]
      fin_cases i <;> simp [point,unpoint,add_comm]
    rw [h₂,point_unpoint] at h₁
    exact h₁
  rw [← fderiv_comp_add_right,he.fderiv_eq]
  have hc : HasFDerivAt (fun y => mover C V y (f x))
      ((ContinuousLinearMap.apply ℂ E (f x)).restrictScalars ℝ |>.comp
        (fderiv ℝ (mover C V) (Pi.single 0 s))) (Pi.single 0 s) :=
    ((ContinuousLinearMap.apply ℂ E (f x)).restrictScalars ℝ).hasFDerivAt.comp _ hm
  rw [hc.fderiv]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
