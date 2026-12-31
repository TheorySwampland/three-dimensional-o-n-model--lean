module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Wall.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Heat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Translation of the single sensor measured by prediction
on an arbitrary distant wall. Take the reverse estimate once
on the unexpanded marked residual. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Mesh.Root (Nets)
open Response.Annulus (charge)
open Selection.Observation.Estimate.Discrete.Change
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report
open Equator.Trace.Source.Local.Report.External
open Equator.Trace.Source.Local.Report.External.Shell (Panel Equipped)
open scoped Topology

variable {ν : Grid.Law} {α κ A D β P K : ℝ} {k n : ℕ}


open Real (exp)
open Rigid.Special.WallFilter.Score (full_local wallReading_le_of_continuous)
open Selection.Network.Eliminate.Origin.Cap.Law (scales reach_fits)

variable {c C ρ d : ℝ}

theorem change_tail (hp : Parameters α κ) (hA : 1 < A*ρ) (hd : 0 < d)
    (hc : 0 < c) (hC : 0 < C) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n in atTop,
      let h := reportScale α κ n
      let M := depth A h
      1 ≤ M → 2 * (h*M) ≤ 1/4 →
        D * h⁻¹^7 * M^24 * Real.sqrt (C * exp (-(c * (d*M)^ρ))) ≤ h := by
  have hh := reportScale_bound hp.alpha hp.kappa
  have ht := cutoff_decay hh (show 0 < c * d^ρ by positivity) hA ((66:ℕ):ℝ)
  filter_upwards [ht,(hh.tendsto_zero.const_mul (D * Real.sqrt C)).eventually_le_const
    (by simp : D * Real.sqrt C * 0 < 1)] with n he hn h M hM hs
  have hh' : 0 < h := reportScale_pos ..
  have hm : M ≤ h⁻¹ := by rw [inv_eq_one_div,le_div_iff₀ hh']; linarith only [hs]
  have hu : Real.sqrt (C * exp (-(c * (d*M)^ρ))) ≤ Real.sqrt C * h^33 := by
    rw [Real.mul_rpow hd.le (by linarith : 0 ≤ M),← mul_assoc,Real.sqrt_mul hC.le]
    rw [Real.rpow_natCast] at he
    refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt he).trans_eq ?_) (Real.sqrt_nonneg _)
    change Real.sqrt (h^66) = h^33
    rw [show 66 = 33*2 by decide,pow_mul,Real.sqrt_sq (by positivity)]
  calc
    _ ≤ D * h⁻¹^7 * h⁻¹^24 * (Real.sqrt C * h^33) := by gcongr
    _ = (D * Real.sqrt C * h) * h := by field_simp
    _ ≤ h := mul_le_of_le_one_left hh'.le hn

theorem full_prediction (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P) (hu : Rigid.More.Uniform 1 ν W k D β P)
    (hc₀ : 0 < c) (hC₀ : 0 < C) (hρ : 1 < A*ρ) (hv : ReverseMoment ν ρ c C)
    (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      let M := depth A h
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {r : ℕ} {B : Stokes.Potential} {R : Finset Site} {x : Point 2} {i : Fin 3},
        16*n ≤ r → Supported B 2 →
        Region B (fun _ : Fin 1 => x) (fun _ => Pi.single i 1) n (h*M) R →
        R ⊆ box (3*n) → ‖x‖ ≤ 3 →
        (∀ i j q, q ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ q (B i j) y‖ ≤ K) →
        ∀ d : Fin 2, prediction (residual z n h x i d R
          (Stokes.full ν W (Grid.heights k D) k n h M B)) r ≤ 2*h := by
  let a := Rigid.decay β/2
  have hd : 0 < a := half_pos (Rigid.decay_pos hβ)
  have h₀ := (zero_lt_one.trans hA).le
  obtain ⟨N,hN⟩ := eventually_atTop.1 hv
  have hl := ((reportScale_bound hp.alpha hp.kappa).tendsto_zero.const_mul 128).eventually_le_const
    (by norm_num : (128:ℝ)*0 < 1)
  filter_upwards [wall_motion hν W hk hc hr hp hA hsize hβ hP hu hK,
    price_le hp hA hβ W k K,change_tail hp hρ hd hc₀ hC₀ (residualPrice_pos W hk hK),
    scales hp h₀,reach_fits hp h₀ one_pos 1,eventually_ge_atTop N,hl]
    with n hm hf ht hs hfit hn hl' h M z r B R x i hw ho hg hR hx ha d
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
  have hb (y) : IsBoundedObservable (F y) := (hlocal y).1
  obtain ⟨hb',hs'⟩ := residual_local (R := R) (z := z) hs hl' hw hx hreach hb
    (fun y => (hlocal y).2) i d
  have hv' : wallReading ν (residual z n h x i d R F) r ≤ h * exp (-(a*M)) := by
    refine le_trans (wallReading_le_of_continuous hν hr' hb'.1 (hb'.integrable ν) hs' ?_) hf
    intro X hx' ht'
    rw [integral_residual hR hb ⟨hx'.measurable,1,hx'.unit⟩]
    exact hm hw ho hg hR (fun _ => hx) ha hx' ht' (fun _ => d)
  obtain ⟨hi,he⟩ := residual_moment hν W H hk hK hs hl' hw hreach hx i d R ha
  refine ((hN r (by omega)).prediction_le hν hr' (by positivity : 0 ≤ a*M) hh
    hb'.1 hs' (hb'.integrable ν) hi hv').trans ?_
  rw [two_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)).trans
    (ht hM hs.small))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
