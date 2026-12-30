module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Heat
import Mathlib.Tactic.Linarith

/-! Apply the reverse estimate once to the entire unexpanded sum.
No change of law is used on its individual affine or Taylor entries. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score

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

variable {ν : Grid.Law} {α κ A D β P K c₀ C₀ ρ : ℝ} {k : ℕ}

/-- On every distant wall the full, nonlinear response has small free prediction. -/
theorem full_prediction (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P) (hu : Rigid.More.Uniform 0 ν W k D β P)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hρ : 1 < A*ρ) (hv : ReverseMoment ν ρ c₀ C₀)
    (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      ∀ {r : ℕ} {B : Stokes.Potential}, 16*n ≤ r → Supported B 2 →
        (∀ i j q, q ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ q (B i j) y‖ ≤ K) →
        prediction (assemble n (Stokes.full ν W (Grid.heights k D) k n h (depth A h) B)) r ≤
          2*h := by
  let d := Rigid.decay β/2
  have hd : 0 < d := half_pos (Rigid.decay_pos hβ)
  have h₀ := (zero_lt_one.trans hA).le
  have he := momentPrice_pos W hk hK
  obtain ⟨N,hN⟩ := eventually_atTop.1 hv
  filter_upwards [wall_motion hν W hk hc hr hp hA hsize hβ hP hu hK,
    price_le hp hA hβ W k K,change_tail hp hρ hd hc₀ hC₀
      (by positivity : 0 < 729 * momentPrice W k K),
    scales hp h₀,reach_fits hp h₀ one_pos 1,eventually_ge_atTop N]
    with n hm hf ht hs hfit hn h r B hw ho ha
  let M := depth A h
  let H := Grid.heights k D
  let F := Stokes.full ν W H k n h M B
  have hM : 1 ≤ M := hs.depth
  have hh : 0 < h := hs.spacing
  have hp' := hs.positive
  have hr' : 0 < r := by omega
  simp only [one_mul,Nat.floor_natCast] at hfit
  have hreach : Grid.Net.reach (n*h) M + 3*n ≤ r := by
    change Grid.Net.reach (n*h) M ≤ n at hfit
    omega
  have hlocal := full_local hν W H hk hs hK ha
  have hb (x) : IsBoundedObservable (F x) := (hlocal x).1
  have hb' := assemble_bounded hb n
  have hs' : DependsOn (assemble n F) (box r : Set Site) :=
    assemble_support (fun x => (hlocal x).2) hreach
  have hv' : wallReading ν (assemble n F) r ≤ h * exp (-(d*M)) := by
    refine le_trans (wallReading_le_of_continuous hν hr' hb'.1 (hb'.integrable ν) hs' ?_) hf
    intro X hx hx'
    rw [assemble_integral hb ⟨hx.measurable,1,hx.unit⟩]
    exact hm hw ho ha hx hx'
  have hμ : Grid.Input ν (Grid.Net.reach (n*h) M + 3*n) (freeCube r) :=
    .inr ⟨r,hreach,rfl⟩
  obtain ⟨hi,hl⟩ := assemble_moment (F := F) hp'
    (by positivity : 0 ≤ momentPrice W k K * h⁻¹^3 * M^24)
    (fun _ hx => full_moment hν W H hk hs hK ha hx hμ)
  refine ((hN r (by omega)).prediction_le hν hr' (by positivity : 0 ≤ d*M) hh
    hb'.1 hs' (hb'.integrable ν) hi hv').trans ?_
  rw [← mul_assoc,← mul_assoc] at hl
  rw [two_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _)).trans
    (ht hM hs.small))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score
