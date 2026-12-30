module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Linear.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Linear.Affine
import Mathlib.Tactic.Ring

/-! Uniform smooth Stokes estimate on the averaged physical tensor
at every wall beyond sixteen mesh radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Linear

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Discrete.Change
open Equator.Trace.Source.Local.Report
open Equator.Trace.Source.Local.Report.External
open Selection.Network.Eliminate.Origin.Cap.Law (scales reach_fits)
open Filter
open Mesh.Root (Nets)
open Real (exp)
open Selection.Observation.Estimate.Discrete (Raw)
open Stokes (linearArray)

variable {ν : Grid.Law} {α κ A D β P K c₀ C₀ ρ : ℝ} {k n : ℕ}

private theorem sample_read (W : Grid.Window) (H : Grid.Marks) (hn : 0 < n)
    (B : Stokes.Potential) (g : ℕ → ℝ) :
    read n (Mesh.sample (Grid.Net.reading W ν H k) g A n) (strain n B) =
      Score.assemble n (linearArray ν W H k A B (g n) n) := by
  rw [read_eq hn]
  refine congrArg (Score.assemble n) ?_
  funext x σ
  rw [linearArray,Mesh.physical,contraction_smul_right]
  rfl

theorem stokes (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P) (hu : Rigid.More.Uniform 0 ν W k D β P)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hρ : 1 < A*ρ) (hv : ReverseMoment ν ρ c₀ C₀)
    (hK : 0 < K) :
    ∃ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let g := reportScale α κ
      let Y := reading (Grid.Net.reading W ν (Grid.heights k D) k) g A n
      ∀ {r : ℕ} {B : Stokes.Potential}, 16*n ≤ r → Supported B 2 →
        (∀ i j q, q ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ q (B i j) y‖ ≤ K) →
        prediction (read n Y (strain n B)) r ≤ C * g n^ε := by
  let H := Grid.heights k D
  obtain ⟨ε,hε,C,hC,ha⟩ := affine hν W hk hc hr hp hA hsize hβ hP hu hc₀ hC₀ hρ hv hK
  obtain ⟨F,hF,hf⟩ := entries hν W H hk hp (zero_lt_one.trans hA).le
  obtain ⟨J,hJ,hj⟩ := read_price
  refine ⟨min ε (1/2),lt_min hε (by norm_num),C + J*F*(6*K),by positivity,?_⟩
  filter_upwards [ha,hf,hj,eventually_gt_atTop 0] with n h₁ h₂ h₃ hn g Y r B hw ho hb
  let U := Mesh.sample (Grid.Net.reading W ν H k) g A n
  let T := strain n B
  have hh : 0 < g n := reportScale_pos ..
  have hle : g n ≤ 1 := reportScale_le_one ..
  have hx : IsBoundedObservable (read n U T) ∧ prediction (read n U T) r ≤ C * g n^ε := by
    unfold U T
    rw [sample_read W H hn]
    exact h₁ hw ho hb
  have hxy : Entries n (U-Y) (F * g n ^ (1/2:ℝ)) := h₂.1
  have he := h₃ (T := T) hw (by positivity) hxy (by positivity : 0 ≤ 6*K)
    (fun x _ => Stokes.strain_bound B (Stress.position (mesh n) x)
      (fun i j => hb i j 2 (by decide) _))
  have hy := predict_sub hx.1 (hxy.read_bounded T) r
  rw [read_sub,sub_sub_cancel,← read_sub] at hy
  refine hy.trans ((add_le_add hx.2 he).trans ?_)
  rw [add_mul,show J*(F * g n ^ (1/2:ℝ))*(6*K) = J*F*(6*K) * g n ^ (1/2:ℝ) by ring]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hle (min_le_left _ _)) hC.le)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hle (min_le_right _ _))
      (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Linear
