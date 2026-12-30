module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Lattice.Potential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Regular
import ONModel3D.StatisticalMechanics.Stiffness.Joint.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two applications of the scalar mean value theorem turn a mixed
centered difference into an exact mixed derivative within two mesh steps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Lattice

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw vector diff shift_sum)
open Displacement (step central divergence)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul shift_sub shift_shift)
open Response (mesh mesh_val)
open Selection.Observation.Estimate.Discrete.Common
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (axisDerivative_comm)

variable {h : ℝ} {g : RealTest} {n : ℕ}

private noncomputable def slope (h : ℝ) (i : Fin 3) (f : Point 2 → ℝ) (x : Point 2) :=
  (h⁻¹/2) * (f (x + h • (Pi.single i 1 : Point 2)) - f (x - h • (Pi.single i 1 : Point 2)))

private theorem slope_value (hh : 0 < h) (i : Fin 3) (x : Point 2)
    {f f' : Point 2 → ℝ} (hd : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => f (x + u • (Pi.single i 1 : Point 2)))
        (f' (x + t • (Pi.single i 1 : Point 2))) t) :
    ∃ y, ‖y - x‖ ≤ h ∧ slope h i f x = f' y := by
  let e : Point 2 := Pi.single i 1
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => f (x + u • e))
    (fun u => f' (x + u • e)) (by linarith : -h < h)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  refine ⟨x + t • e,?_,?_⟩
  · rw [add_sub_cancel_left,norm_smul,show ‖e‖ = 1 by simp [e,Pi.norm_single],
      mul_one,Real.norm_eq_abs]
    exact abs_le.mpr ⟨ht.1.le,ht.2.le⟩
  rw [he,slope,neg_smul,← sub_eq_add_neg,show h - -h = 2*h by ring]
  unfold e
  ring

private theorem line (g : RealTest) (i : Fin 3) (x : Point 2) (t : ℝ) :
    HasDerivAt (fun u : ℝ => g (x + u • (Pi.single i 1 : Point 2)))
      (axisDerivative i g (x + t • (Pi.single i 1 : Point 2))) t := by
  have hs : HasDerivAt (fun u : ℝ => x + u • (Pi.single i 1 : Point 2)) (Pi.single i 1) t := by
    simpa only [one_smul] using
      ((hasDerivAt_id' t).smul_const (Pi.single i 1 : Point 2)).const_add x
  exact g.differentiableAt.hasFDerivAt.comp_hasDerivAt t hs

private theorem mixed (hh : 0 < h) (g : RealTest) (i a : Fin 3) (x : Point 2) :
    ∃ y, ‖y - x‖ ≤ 2*h ∧
      slope h a (slope h i g) x = axisDerivative a (axisDerivative i g) y := by
  let v := h • (Pi.single i 1 : Point 2)
  have hd (t : ℝ) : HasDerivAt
      (fun u : ℝ => slope h i g (x + u • (Pi.single a 1 : Point 2)))
      (slope h i (axisDerivative a g) (x + t • (Pi.single a 1 : Point 2))) t := by
    have h₁ := line g a (x+v) t
    have h₂ := line g a (x-v) t
    simpa only [slope,Pi.sub_apply,v,add_right_comm x v,sub_add_eq_add_sub] using!
      (h₁.sub h₂).const_mul (h⁻¹/2)
  obtain ⟨z,hz,he⟩ := slope_value hh a x hd
  obtain ⟨y,hy,hf⟩ := slope_value hh i z (line (axisDerivative a g) i z)
  refine ⟨y,(norm_sub_le_norm_sub_add_norm_sub y z x).trans ?_,?_⟩
  · linarith only [hy,hz]
  rw [he,hf,axisDerivative_comm]

theorem position_step (a : Spacing) (z : Site) (i : Fin 3) :
    Stress.position a (z + step i) =
        Stress.position a z + a.val • (Pi.single i 1 : Point 2) ∧
      Stress.position a (z - step i) =
        Stress.position a z - a.val • (Pi.single i 1 : Point 2) := by
  constructor <;> funext b <;> by_cases hb : b = i <;>
    simp [Stress.position,step,hb,mul_add,mul_sub]

private theorem sampled (a : Spacing) (f : Point 2 → ℝ) (i : Fin 3) :
    diff a i (f ∘ Stress.position a) = slope a.val i f ∘ Stress.position a := by
  funext z
  simp only [diff,slope,Function.comp_apply,(position_step a z i).1,(position_step a z i).2]

theorem second_bound (hn : 0 < n) (hg : ∀ x, ‖iteratedFDeriv ℝ 3 g x‖ ≤ 1)
    (i a : Fin 3) (z : Site) :
    |second n (g ∘ Stress.position (mesh n)) i a z - derivative n g i a z| ≤ 2 * (n:ℝ)⁻¹ := by
  let x := Stress.position (mesh n) z
  let F := axisDerivative a (axisDerivative i g)
  obtain ⟨y,hy,he⟩ := mixed (mesh n).property g i a x
  have hd (p : Point 2) : ‖fderiv ℝ F p‖ ≤ 1 := by
    rw [← norm_iteratedFDeriv_one]
    exact (Stokes.axis_bound _ _ 1 p).trans ((Stokes.axis_bound g i 2 p).trans (hg p))
  have hl := (convex_univ (𝕜 := ℝ) (E := Point 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => F.differentiableAt (x := p)) (fun p _ => hd p) (Set.mem_univ x) (Set.mem_univ y)
  rw [Real.norm_eq_abs,one_mul] at hl
  rw [second,sampled,sampled,Function.comp_apply,he]
  rw [mesh_val hn] at hy
  exact hl.trans hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Lattice
