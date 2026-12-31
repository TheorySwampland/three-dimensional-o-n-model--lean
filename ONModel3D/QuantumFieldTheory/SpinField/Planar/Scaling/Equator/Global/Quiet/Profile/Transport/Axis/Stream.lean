module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Lattice.Potential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Place

/-! Realize the requested unit axis by a compact potential
whose solenoidal velocity is constant in the unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report.External
open Rigid.Special.WallFilter
open Selection.Network.Eliminate.Origin.Cap
open scoped Topology ContDiff

variable {i : Fin 3} {n : ℕ} {x : Point 2}

open OrderedPhase.Wick (axisDerivative)

structure Stream (i : Fin 3) where
  P : Stokes.Potential
  supported : Supported P 2
  steady : ∀ y, ‖y‖ < 1 → Flux.field (Stokes.velocity P) y = Pi.single i 1

open Rigid.Special.WallFilter.Lattice (potential)
private theorem velocity (g : RealTest) (i j b : Fin 3) :
    Stokes.velocity (potential g i j) b =
      (if b = j then axisDerivative i g else 0) -
      (if b = i then axisDerivative j g else 0) := by
  simp only [Stokes.velocity,map_sub,Finset.sum_sub_distrib,potential]
  refine congrArg₂ (· - ·) ?_ ?_
  · by_cases h : b = j <;> simp [h,apply_ite]
  by_cases h : b = i <;> simp [h,apply_ite]

theorem stream_exists (i : Fin 3) : Nonempty (Stream i) := by
  obtain ⟨j,hj⟩ := exists_ne i
  let b : ContDiffBump (0 : Point 2) := ⟨1, 2, one_pos, one_lt_two⟩
  let F : Point 2 → ℝ := fun x => x j * b x
  have hc : HasCompactSupport F := b.hasCompactSupport.mul_left
  have hd : ContDiff ℝ ∞ F := (contDiff_apply ℝ _ j).mul b.contDiff
  let ψ : RealTest := hc.toSchwartzMap hd
  have he (y : Point 2) (hy : 2 ≤ ‖y‖) : ψ y = 0 := by
    have hn : y ∉ Function.support b := by
      rw [b.support_eq, Metric.mem_ball, dist_zero_right]
      exact hy.not_gt
    change y j * b y = 0
    rw [Function.notMem_support.mp hn,mul_zero]
  refine ⟨potential ψ j i,Lattice.supported he j i,?_⟩
  intro y hy
  have hg : ⇑ψ =ᶠ[𝓝 y] fun p => p j := by
    filter_upwards [(continuous_norm.tendsto y).eventually_lt_const hy] with p hp
    change p j * b p = p j
    rw [b.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall, dist_zero_right]
      using hp.le),mul_one]
  have e (k : Fin 3) : axisDerivative k ψ y = (Pi.single k 1 : Point 2) j := by
    change fderiv ℝ ψ y (Pi.single k 1) = _
    rw [hg.fderiv_eq,(hasFDerivAt_apply (𝕜 := ℝ) j y).fderiv]
    rfl
  funext k
  change Stokes.velocity (potential ψ j i) k y = _
  rw [velocity]
  change ((if k = i then axisDerivative j ψ else (0 : RealTest)) y -
    (if k = j then axisDerivative i ψ else (0 : RealTest)) y) = _
  have hz : (0 : RealTest) y = 0 := rfl
  by_cases hki : k = i
  · subst k
    rw [ite_eq_left rfl,ite_eq_right hj.symm,hz,e,Pi.single_eq_same,Pi.single_eq_same,sub_zero]
  rw [ite_eq_right hki,hz,Pi.single_eq_of_ne hki]
  split
  · rw [e,Pi.single_eq_of_ne hj,sub_zero]
  rw [hz,sub_zero]

def stream (i : Fin 3) := Classical.choice (stream_exists i)

theorem Stream.near (s : Stream i) (hx : ‖x‖ < 1) :
    Flux.field (Stokes.velocity s.P) =ᶠ[𝓝 x] fun _ => Pi.single i 1 := by
  filter_upwards [(continuous_norm.tendsto x).eventually_lt_const hx] with y hy
  exact s.steady y hy

theorem Stream.outside (s : Stream i) (hx : 2 < ‖x‖) :
    Flux.field (Stokes.velocity s.P) =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(continuous_norm.tendsto x).eventually_const_lt hx] with y hy
  exact s.supported.velocity hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
