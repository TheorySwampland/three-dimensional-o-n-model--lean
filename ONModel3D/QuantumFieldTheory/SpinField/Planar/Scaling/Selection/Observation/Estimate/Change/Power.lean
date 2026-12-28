module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Range

/-! # Pay the growing wall ratio with half the mesh gain -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical Filter Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Equator.Peak.Wall (terminal tendsto_terminal)
open Speed (error)
open scoped Topology

variable {h : ℕ → ℝ} {a η α κ C G τ ξ δ : ℝ}

theorem half_power (hh : ReportScaleBound h a η) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, h (terminal (t/2)) ^ δ ≤
      error η t ^ (a * δ * (1/4 : ℝ)^η) := by
  have ht : Tendsto (fun t : ℝ => t/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [ht.eventually (tendsto_terminal.eventually (hh.power_bound hδ)),
    ht.eventually terminal_log, eventually_gt_atTop (0:ℝ)] with t hp hl hm
  refine hp.trans ?_
  have ha := hh.amplitude
  rw [stretchedError,error,← Real.exp_mul,Real.exp_le_exp,neg_mul,neg_le_neg_iff]
  have hv := Real.rpow_le_rpow (by positivity : 0 ≤ t/2/2) hl.1 hh.exponent.le
  rw [show t/2/2 = t * (1/4) by ring,Real.mul_rpow hm.le (by norm_num)] at hv
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ a*δ))

theorem span_power (hC : 0 < C) (hξ : 0 < ξ) (hp : Parameters α κ)
    (hη : ξ < 1/200 * (α/20) * κ) (hδ : 0 < δ) (hG : 0 < G) (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t : ℝ in atTop,
      span C ξ t * reportScale α κ (terminal (t/2)) ^ δ ≤ τ ∧
      16 * (2 * G * span C ξ t ^ 28 * reportScale α κ (terminal (t/2)) ^ δ) ≤
        reportScale α κ (terminal t) ^ ε := by
  let η := 1/200 * (α/20) * κ
  let a := (((1 / 2 : ℝ) ^ (α / 20) / 2) ^ κ)
  let ε := a * (δ/2) * (1/4 : ℝ)^η
  have hh : ReportScaleBound (reportScale α κ) a η := reportScale_bound hp.alpha hp.kappa
  have ha := hh.amplitude
  have he : 0 < ε := by unfold ε; positivity
  have hlim := (report_negligible hh he hξ hη (C*28)).const_mul ((2:ℝ)^28)
  rw [mul_zero] at hlim
  refine ⟨ε,he,?_⟩
  filter_upwards [half_power hh (half_pos hδ),report_lower hp.alpha hp.kappa,
    hlim.eventually_le_const (by positivity : 0 < min τ (1/(32*G))),
    eventually_ge_atTop (0:ℝ)] with t hx ht hb ht₀
  let u := reportScale α κ (terminal (t/2))
  let v := reportScale α κ (terminal t)
  let T := span C ξ t
  have hu : 0 < u := reportScale_pos ..
  have hv : 0 < v := reportScale_pos ..
  have hT : 1 ≤ T := span_one hC ht₀ _
  have hT' := zero_lt_one.trans_le hT
  have hcmp : u^(δ/2) ≤ v^ε :=
    hx.trans (Real.rpow_le_rpow (Speed.error_pos _ _).le ht he.le)
  have hmain : T^28 * u^(δ/2) ≤ min τ (1/(32*G)) := by
    refine (mul_le_mul_of_nonneg_left hcmp (pow_nonneg hT'.le 28)).trans ?_
    refine le_trans (le_of_eq ?_) hb
    dsimp only [T,span,v]
    rw [mul_pow,← Real.rpow_mul_natCast (Speed.error_pos _ _).le,neg_mul,
      Real.rpow_neg (Speed.error_pos _ _).le]
    push_cast
    ring
  have hu' : u^(δ/2) ≤ 1 :=
    Real.rpow_le_one hu.le (reportScale_le_one ..) (half_pos hδ).le
  have hu'' : u^δ = u^(δ/2) * u^(δ/2) := by rw [← Real.rpow_add hu,add_halves]
  constructor
  · have hpow : T ≤ T^28 := le_self_pow₀ hT (by decide)
    exact (mul_le_mul hpow (hu''.trans_le (mul_le_of_le_one_right (by positivity) hu'))
      (Real.rpow_nonneg hu.le _) (by positivity)).trans (le_min_iff.mp hmain).1
  have hfee := (le_div_iff₀' (by positivity : 0 < 32*G)).mp (le_min_iff.mp hmain).2
  change 16 * (2*G*T^28*u^δ) ≤ v^ε
  rw [hu'']
  exact (le_of_eq (by ring : 16 * (2*G*T^28*(u^(δ/2)*u^(δ/2))) =
    32*G*(T^28*u^(δ/2))*u^(δ/2))).trans
      ((mul_le_of_le_one_left (by positivity) hfee).trans hcmp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
