module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Total

/-! Compactness makes the extended map close to the identity in
first derivative. The estimate holds simultaneously at every point
of space for sufficiently small times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff

variable {x y w : Point 2} {s t ρ : ℝ} {j : Fin 3}

def Near (s : ℝ) (x : Point 2) :=
  1/2 < divisor s x ∧ divisor s x < 2 ∧
    ‖fderiv ℝ (total s) x - ContinuousLinearMap.id ℝ (Point 2)‖ ≤ 1/8

def Small (s : ℝ) := ∀ x : Point 2, Near s x

theorem divisor_zero (x : Point 2) : divisor 0 x = 1 :=
  by simp [divisor,parameter,Chart.den_zero]

theorem gradient_at (x : Point 2) :
    ContinuousAt (fun z : ℝ × Point 2 => fderiv ℝ (total z.1) z.2) (0,x) := by
  let F (z : ℝ × Point 2) := total z.1
  have hs := total_smooth (show 0 < divisor 0 x by rw [divisor_zero]; norm_num)
  have hg : ContDiffAt ℝ ∞ (fun z : (ℝ × Point 2) × Point 2 => (z.1.1,z.2)) ((0,x),x) :=
    by fun_prop
  have hc : ContDiffAt ℝ ∞ (Function.uncurry F) ((0,x),x) :=
    hs.comp _ (g := Function.uncurry total) (f := fun z : (ℝ × Point 2) × Point 2 => (z.1.1,z.2)) hg
  exact (ContDiffAt.fderiv (f := F) (g := Prod.snd)
    hc (contDiffAt_snd (n := ∞)) (by simp)).continuousAt

theorem near_zero (x : Point 2) : ∀ᶠ z : ℝ × Point 2 in 𝓝 (0,x), Near z.1 z.2 := by
  have hd : Tendsto (fun z : ℝ × Point 2 => divisor z.1 z.2) (𝓝 (0,x)) (𝓝 1) :=
    (divisor_zero x) ▸ divisor_smooth.continuous.tendsto (0,x)
  have hh := ((gradient_at x).sub (continuousAt_const
    (y := ContinuousLinearMap.id ℝ (Point 2)))).norm.tendsto
  simp only [Pi.sub_apply,total_zero,fderiv_id,sub_self,norm_zero] at hh
  filter_upwards [hd.eventually_const_lt (by norm_num : (1:ℝ)/2<1),
    hd.eventually_lt_const (by norm_num : (1:ℝ)<2),
    hh.eventually_le_const (by norm_num : (0:ℝ)<1/8)] with z h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem small : ∀ᶠ s in 𝓝 (0:ℝ), Small s := by
  have h : ∀ᶠ s in 𝓝 (0:ℝ), ∀ x ∈ Metric.closedBall (0:Point 2) 90, Near s x :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun x _ => near_zero x
  filter_upwards [h] with s hs x
  by_cases hx : 90 < ‖x‖
  · rw [Near,divisor,parameter_outside hx.le,Chart.den_zero,
      (outer_fixed hx s).fderiv_eq,fderiv_id,sub_self,norm_zero]
    norm_num
  apply hs
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
