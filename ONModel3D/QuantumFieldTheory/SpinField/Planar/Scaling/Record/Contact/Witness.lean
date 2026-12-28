module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Window

/-! A single increasing subsequence carries the flat weights, the
vanishing second moment and the weak contact limit. The pair of
bridge estimates is needed only along such subsequences. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Filter NonGaussian Axis QFTInfra.Foundation
open IntegerCharge.Growth.History (State)
open Harmonic.Spatial (point)
open scoped Topology

/-- Contact is tested on the actual charge kernel, with its own box mass. -/
structure Concentrated (ν : State) (u : ℕ → ℕ) : Prop where
  increasing : StrictMono u
  moment : Tendsto (fun n => secondMoment ν (u n)) atTop (𝓝 0)
  separated : ∀ d ε : ℝ, 0 < d → 0 < ε → ∀ᶠ n in atTop, ∀ x : Site, d ≤ ‖point (u n) x‖ →
    ((2:ℝ)^(u n))^3 * Charge.kernel ν x / Charge.mass ν (2^(u n)) ≤ ε
  limit : ∀ f : Point 2 → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => (∑' x : Site, Charge.kernel ν x * f (point (u n) x)) /
      Charge.mass ν (2^(u n))) atTop (𝓝 (f 0))

variable {ν : State} {u : ℕ → ℕ} {M : ℝ}

theorem flat_contact (hν : IsFreeBoundaryState betaChi ν) (hM : 0 < M)
    (hw : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j)
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * Charge.mass ν (2^j) ≤ volumeWeight ν j) :
    ∃ v : ℕ → ℕ, Flat ν v (2*M) ∧ Concentrated ν v := by
  obtain ⟨v,hv,hthin⟩ := flat_window hν hM hw h
  let t (n : ℕ) := v n + n
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => Nat.le_add_left ..) tendsto_id
  obtain ⟨w,hw,hm⟩ := strictMono_subseq_of_tendsto_atTop ht
  have hh (f : Point 2 → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :=
    (dirac_of_thin hν (fun n => (hthin n).2) hf hc).comp hw.tendsto_atTop
  refine ⟨t ∘ w,hv.subseq hw,hm,?_,?_,hh⟩
  · let f (x : Point 2) := max 0 (1-‖x‖^2)
    have hf : Continuous f := by unfold f; fun_prop
    have hc : HasCompactSupport f := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Point 2) 1) fun x hx => ?_
      rw [Metric.mem_closedBall,dist_zero_right] at hx
      exact max_eq_left (sub_nonpos.mpr (one_le_pow₀ (le_of_not_ge hx)))
    have he := (hh f hf hc).const_sub 1
    rw [show f 0 = 1 by simp [f],sub_self] at he
    refine he.congr fun n => ?_
    change 1 - ((∑' x : Site, Charge.kernel ν x * max 0 (1-‖point (t (w n)) x‖^2)) /
      Charge.mass ν (2^(t (w n)))) = secondMoment ν (t (w n))
    rw [moment_complement hν,sub_sub_cancel]
  intro d ε hd he
  filter_upwards [hw.tendsto_atTop.eventually (separated_of_thin hν (fun n => (hthin n).1) hd),
    hw.tendsto_atTop.eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const he)]
    with n hn hn'
  exact fun x hx => (hn x hx).trans hn'

theorem Concentrated.failure (hν : IsFreeBoundaryState betaChi ν) (h : Concentrated ν u) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * Charge.mass ν (2^j) ≤ volumeWeight ν j := by
  intro hc
  obtain ⟨b,hb,he⟩ := (moment_iff hν).mp hc
  obtain ⟨n,hn,hn'⟩ := ((h.increasing.tendsto_atTop.eventually he).and
    (h.moment.eventually_lt_const hb)).exists
  exact hn'.not_ge hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
