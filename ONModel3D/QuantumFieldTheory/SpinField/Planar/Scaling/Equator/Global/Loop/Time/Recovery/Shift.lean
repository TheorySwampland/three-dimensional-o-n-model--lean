module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Prefix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed shift of the angular table changes only the constant
in a cost estimate. The earlier aperture admits all the required
labels as points of one compact subinterval of the unit interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory Set Real StatisticalMechanics
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open NonGaussian (betaChi)
open Plane (entropy)
open Window (aperture lossRate table)

variable {S : Finset Sweep.Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {α p z C D γ q : ℝ} {T t : ℕ → ℝ} {k : ℕ → ℕ}

variable {x a b u H K : ℝ} {j : ℕ}

open Solo (signal cap)


open Probe.Straight
open UniqueCFT.Selection.WingMotion (freeSlope)

theorem Cost.back {F : ℕ → ℝ → ℝ} (h : Cost t γ F) (m : ℕ) :
    Cost t γ (fun j => F (j-m)) := by
  have hs : Tendsto (fun j : ℕ => j-m) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (m+n)] with j hj
    omega
  refine ⟨hs.eventually h.regular,fun a b hab => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.upper a b hab
  refine ⟨C*exp (γ*m),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop m,hs.eventually hc] with j hj hu
  rw [mul_assoc,← exp_add,show γ*(m:ℝ)+ -γ*(j:ℝ) = -γ*((j-m:ℕ):ℝ) by
    rw [Nat.cast_sub hj]
    ring]
  exact hu

theorem back_scale (z : ℝ) {m j : ℕ} (hm : m ≤ j) (u : ℝ) :
    exp (aperture z (j-m)) * (u / exp (16*m)) = exp (aperture z j) * u := by
  rw [show aperture z (j-m) = aperture z j + 16*m by
    unfold aperture
    rw [Nat.cast_sub hm]
    ring,exp_add,mul_assoc,mul_div_cancel₀ _ (exp_pos _).ne']

variable {r s : ℝ}

theorem Calm.back_bound (h : Calm (entropy ν) α p z γ t)
    (hν : IsFreeBoundaryState betaChi ν) {m : ℕ} (hm : m ≤ j)
    (hr : 0 < r) (hu : u ∈ Icc r (exp (16*m))) (y : ℝ) :
    |freeSlope (entropy ν) (exp (aperture z j) * u) y -
      freeSlope (entropy ν) (exp (aperture z (j-m))) y| ≤
        ((r/exp (16*m))^p)⁻¹ * remainder (entropy ν) p z (j-m) y := by
  have hl := div_pos hr (exp_pos (16*m))
  have hu' : u/exp (16*m) ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos (hr.trans_le hu.1) (exp_pos _), (div_le_one (exp_pos _)).mpr hu.2⟩
  have hv := rpow_le_rpow hl.le (div_le_div_of_nonneg_right hu.1 (exp_pos _).le) h.power.1.le
  rw [le_inv_mul_iff₀ (rpow_pos_of_pos hl p),← back_scale z hm u]
  exact (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans
    (relative_le hν h.power.1 (h.aperture_small _) hu' y)

theorem scale_exists (s : ℝ) : ∃ m : ℕ, max s 1 ≤ exp (16*m) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (max s 1)
  exact ⟨m,le_trans (by linarith only [hm,Nat.cast_nonneg (α := ℝ) m]) (add_one_le_exp _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
