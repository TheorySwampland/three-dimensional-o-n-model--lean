module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Moment

/-! Failure of the axial comparison forces concentration of the
normalized charge measure at the origin. The same increasing sequence
works for all tests and gives uniform decay at separated points.
The normalized second moment detects exactly this obstruction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter NonGaussian QFTInfra.Foundation
open IntegerCharge.Growth.History (State)
open Harmonic.Spatial (point)
open Charge (kernel mass)
open scoped Topology

variable {ν : State}

theorem contact (hν : IsFreeBoundaryState betaChi ν)
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop,
      c * mass ν (2^j) ≤ volumeWeight ν j) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ Tendsto (fun n => secondMoment ν (v n)) atTop (𝓝 0) ∧
      (∀ d ε : ℝ, 0 < d → 0 < ε → ∀ᶠ n in atTop, ∀ x : Site, d ≤ ‖point (v n) x‖ →
        ((2:ℝ)^(v n))^3 * kernel ν x / mass ν (2^(v n)) ≤ ε) ∧
      ∀ f : Point 2 → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun n => (∑' x : Site, kernel ν x * f (point (v n) x)) /
          mass ν (2^(v n))) atTop (𝓝 (f 0)) := by
  obtain ⟨u,hu,hh⟩ := thin_windows hν h
  let w (n : ℕ) := u n + n
  have ht : Tendsto w atTop atTop := tendsto_atTop_mono (fun i => Nat.le_add_right (u i) i) hu
  obtain ⟨b,hb,hv⟩ := strictMono_subseq_of_tendsto_atTop ht
  have hp := hb.tendsto_atTop
  refine ⟨w ∘ b,hv,?_,?_,?_⟩
  · let f (x : Point 2) := max 0 (1-‖x‖^2)
    have hf : Continuous f := by unfold f; fun_prop
    have hc : HasCompactSupport f := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Point 2) 1) fun x hx => ?_
      have he : 1 ≤ ‖x‖ := by
        rw [Metric.mem_closedBall,dist_zero_right] at hx
        exact (lt_of_not_ge hx).le
      exact max_eq_left (sub_nonpos.mpr (one_le_pow₀ he))
    have he := (dirac_of_thin hν (fun n => (hh n).2) hf hc).comp hp
    have h₁ : f 0 = 1 := by simp [f]
    rw [h₁] at he
    have h₂ := he.const_sub 1
    rw [sub_self] at h₂
    refine h₂.congr fun n => ?_
    change 1 - ((∑' x : Site, kernel ν x * max 0 (1-‖point (w (b n)) x‖^2)) /
      mass ν (2^(w (b n)))) = secondMoment ν (w (b n))
    rw [moment_complement hν,sub_sub_cancel]
  · intro d ε hd he
    filter_upwards [hp.eventually (separated_of_thin hν (fun n => (hh n).1) hd),
      hp.eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const he)]
      with n hn hn'
    exact fun x hx => (hn x hx).trans hn'
  · exact fun _ hf hc => (dirac_of_thin hν (fun n => (hh n).2) hf hc).comp hp

theorem moment_iff (hν : IsFreeBoundaryState betaChi ν) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop, c * mass ν (2^j) ≤ volumeWeight ν j) ↔
    (∃ b : ℝ, 0 < b ∧ ∀ᶠ j : ℕ in atTop, b ≤ secondMoment ν j) := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c/1048576,by positivity,?_⟩
    filter_upwards [h,eventually_ge_atTop 4] with j hj hj'
    have hu := weight_moment hν (j-4)
    rw [Nat.sub_add_cancel hj',← mul_assoc] at hu
    rw [div_le_iff₀' (by norm_num)]
    exact le_of_mul_le_mul_right (hj.trans hu) (Charge.mass_pos hν _)
  · rintro ⟨b,hb,h⟩
    by_contra he
    obtain ⟨v,hv,ht,_⟩ := contact hν he
    obtain ⟨n,hl,hu⟩ := ((hv.tendsto_atTop.eventually h).and (ht.eventually_lt_const hb)).exists
    exact hu.not_ge hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
