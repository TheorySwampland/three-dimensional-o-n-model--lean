module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Integral.Function
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Disk
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! The exterior-word reading is continuously differentiable up to
the rim of every disk that stays strictly inside the given exterior
configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior

open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (axis inversion ScalarStressKernel)
open Stress.Insertion.Radial
open Stress.Geometry (radius_pos)
open Filter
open scoped Topology RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ} {n : ℕ}
    {w x : Config 2 n} {v : Space G Δ}

open Critical (Spacing)
open Planar.Recovery.Plane.Footprint (planeLift)
open Metric
open scoped ContDiff

variable {D : ℝ} {R : Spacing}

def position (R : Spacing) (w : Config 2 n) (z : ℂ) :=
  w - diagonal n (R.val⁻¹ • planeLift z)

theorem position_continuous (R : Spacing) (w : Config 2 n) : Continuous (position R w) := by
  have hp : Continuous planeLift := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact Complex.continuous_re
    · exact Complex.continuous_im
  refine (continuous_const (y := w)).sub (continuous_pi fun _ => ?_)
  exact (continuous_const (y := R.val⁻¹)).smul hp

theorem smooth (hc : G.IsConformal (fun _ => Δ)) (v : Space G Δ) (l : Fin n → Fin 2)
    (hw : Good (image w)) : ContDiffAt ℝ ∞ (value v l) w := by
  have he : ContDiffAt ℝ ∞ image w := by
    refine contDiffAt_pi.mpr fun i => ?_
    exact (UniqueCFT.Kelvin.inv_smooth (outside hw i)).comp w (contDiffAt_apply ℝ _ i w)
  have hs : ContDiffAt ℝ ∞ (Stress.Insertion.Radial.size Δ) (image w) :=
    scale_smooth hw Δ Finset.univ
  exact (hs.comp w he).mul (contDiffAt_const.inner ℝ ((state_smooth hc l hw).comp w he))

def Clear (R : Spacing) (w : Config 2 n) (D : ℝ) : Prop :=
  ∀ z ∈ closedBall (0:ℂ) D, Good (image (position R w z))

theorem slope {F : Config 2 n → ℝ} (h : Clear R w D)
    (hf : ∀ x, Good (image x) → DifferentiableAt ℝ F x) (e : ℂ) (i : Fin 3)
    (he : ∀ (z : ℂ) (t : ℝ), planeLift (z+t • e) = planeLift z + t • axis i) :
    Integral.Slope D (F ∘ position R w)
      (fun z => R.val⁻¹ * translationDerivative F (position R w z) i) e := by
  intro z hz
  have hd := through (hf _ (h z (ball_subset_closedBall hz)))
    ((-R.val⁻¹) • translation n i)
  rw [map_smul,smul_eq_mul,neg_mul,← mul_neg] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only [Function.comp_apply]
  apply congrArg F
  funext k
  change w k - R.val⁻¹ • planeLift (z+t • e) =
    w k - R.val⁻¹ • planeLift z + t • (-R.val⁻¹ • axis i)
  rw [he]
  module

theorem slope_cont {F : Config 2 n → ℝ} (h : Clear R w D)
    (hf : ∀ x, Good (image x) → ContDiffAt ℝ ∞ F x) (i : Fin 3) :
    ContinuousOn (fun z => R.val⁻¹ * translationDerivative F (position R w z) i)
      (closedBall 0 D) := by
  intro z hz
  have he := ((hf _ (h z hz)).continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := translation n i))
  exact (continuousAt_const.mul ((he.comp (position_continuous R w).continuousAt).neg)).continuousWithinAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior
end
