module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Calm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the angular reading with the two full slopes at the same
time. Both upper bounds include the signed time derivative once. -/

@[expose] public section
noncomputable section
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

def allowance (S : Finset Sweep.Site → ℝ) (α p z γ K H : ℝ) (j : ℕ) (s : ℝ) :=
  (smooth α (driver S p (aperture z j)) s + K*exp (-γ*j) +
    H*Drift.reading S α p j (aperture z j) s) / π

theorem Calm.aperture_small (h : Calm S α p z γ t) (j : ℕ) :
    exp (aperture z j) ≤ 1/16 := by
  have hy : aperture z j ≤ z := sub_le_self _ (by positivity)
  exact (exp_le_exp.mpr hy).trans (h.size.trans (by norm_num))

theorem Calm.z_nonpos (h : Calm S α p z γ t) : z ≤ 0 :=
  exp_le_one_iff.mp (h.size.trans (by norm_num))

theorem aperture_tendsto (z : ℝ) : Tendsto (fun j => exp (aperture z j)) atTop (𝓝 0) := by
  have hu := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (by norm_num : (0:ℝ)<16))
  simpa only [Function.comp_def,aperture,sub_eq_add_neg,exp_add,mul_zero]
    using hu.const_mul (exp z)

theorem Calm.rate (h : Calm S α p z γ t) :
    Tendsto (fun j : ℕ => exp (-γ*j)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,neg_mul] using
    tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop h.gamma)

theorem Calm.tail (h : Calm S α p z γ t) (j : ℕ) :
    (exp (aperture z j))^(3/200:ℝ)/Drift.span j ≤ exp (-γ*j) := by
  have hg : Drift.exponent (10*γ) = γ := by
    rw [Drift.exponent,show 10*γ/10 = γ by ring,min_eq_right h.fast]
  simpa only [hg] using Drift.cut_power (γ := 10*γ) h.z_nonpos
    (le_refl (aperture z j))

theorem Calm.eighth (h : Calm S α p z γ t) (j : ℕ) :
    (exp (aperture z j))^(1/8:ℝ) ≤ exp (-γ*j) := by
  have hg : Drift.exponent (10*γ) = γ := by
    rw [Drift.exponent,show 10*γ/10 = γ by ring,min_eq_right h.fast]
  simpa only [hg] using Drift.sweep_power (γ := 10*γ) h.z_nonpos
    (le_refl (aperture z j))

private theorem compare {X F Z Q W R Y η E S' : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hC : 0 < C) (hη : η ≤ 1)
    (hw : 0 ≤ W) (hz : 0 ≤ Z)
    (hr : R = π/4*|F-X| + π*W + p*Z)
    (hb : π * (Q - C*(p+η)*Z - X) + π*W + p*Z - S' ≤ Y) (hs : S' ≤ E) :
    Q-X ≤ (Y+E+(4+2*π*C/p)*R)/π ∧
    Q-F ≤ (Y+E+(4+2*π*C/p)*R)/π := by
  have hn := mul_nonneg pi_pos.le hw
  have hv := mul_nonneg hp.le hz
  have h₀ := mul_nonneg pi_pos.le (abs_nonneg (F-X))
  have h₁ : π*C*(p+η)*Z ≤ 2*π*C/p*R := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    have hr' : p*Z ≤ R := by linarith only [hr,h₀,hn]
    have hh := mul_le_mul_of_nonneg_left hr' (show 0 ≤ 2*π*C by positivity)
    have hd := mul_le_mul_of_nonneg_right (show p+η ≤ 2 by linarith only [hp',hη])
      (show 0 ≤ π*C*Z*p by positivity)
    linarith only [hd,hh]
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (F-X)) pi_pos.le
  constructor <;> rw [le_div_iff₀ pi_pos] <;>
    linarith only [hr,hb,hs,h₀,h₁,h₂,hn,hv]

theorem Calm.compare (h : Calm (entropy ν) α p z γ t)
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ K H : ℝ, 0 ≤ K ∧ 0 ≤ H ∧ ∀ᶠ j in atTop, ∀ s : ℝ,
      smooth α (signal (entropy ν) (Solo.q p (exp (aperture z j)))) s -
        smooth α (pairLog (entropy ν)) s ≤ allowance (entropy ν) α p z γ K H j s ∧
      smooth α (signal (entropy ν) (Solo.q p (exp (aperture z j)))) s -
        smooth α (Probe.Straight.arm (entropy ν) (Drift.span j)) s ≤
        allowance (entropy ν) α p z γ K H j s := by
  obtain ⟨δ,C,K,hδ,_,hC,hK,hh⟩ := Solo.bound hν h.alpha h.slow
  have hp := h.power.1
  refine ⟨K,4+2*π*C/p,hK.le,by positivity,?_⟩
  filter_upwards [(aperture_tendsto z).eventually_le_const hδ] with j hj s
  have hx := h.aperture_small j
  have hv := smooth_nonneg h.alpha (profile_order hν hp hx) s
  have hw := smooth_nonneg h.alpha (Solo.work_positive hν hp hx) s
  have hb := hh p ⟨hp,by linarith only [h.power.2]⟩ _ s hj
  rw [(Solo.mask_expand hν h.alpha (exp_pos _) C p s).2] at hb
  have hd := hb.trans (sub_le_self _ (mul_nonneg (by norm_num) hv))
  exact Recovery.compare hp (by linarith only [h.power.2]) hC
    (rpow_le_one (exp_pos _).le (by linarith only [hx]) (by norm_num))
    hw (Solo.cap_nonneg hν h.alpha p _ s) rfl hd
    (mul_le_mul_of_nonneg_left (h.eighth j) hK.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
end
