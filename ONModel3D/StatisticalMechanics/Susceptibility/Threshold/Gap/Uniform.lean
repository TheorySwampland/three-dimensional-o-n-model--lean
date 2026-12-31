module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Gap.Record
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Reference

/-! The gain selected from the limiting channels is uniform in the
starting observable, the row, and the observation index. In particular
the remote covariance only pays for the reference prediction. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Gap

open Filter Line

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℕ → Row E} {s : Rate} {J : ℕ → ℕ} {test : ℕ → E → Prop}
    {D : ℕ → ℕ → ℕ → ℝ} {t : ℕ}

theorem Input.of_reference
    (he : ∀ i, D i t = (R i).D) (ht : t+1 ≤ s.t)
    (hr : Orbit.Reference (fun i => D i t) J (t+1) s.B s.c s.C)
    (hl : Orbit.RatioLaw D J s.B)
    (hn : ∀ᶠ i in atTop, ∀ V, test i V → ‖V‖ ≤ s.M)
    (hc : Extracts R s J test) : Input R s J test := by
  refine ⟨?_,hn,?_,hc⟩
  · filter_upwards [hr.bounds] with i hi k hk hj
    have ha := hi k (ht.trans hk) hj
    rw [he i] at ha
    exact ⟨ha.1,fun l h₁ => ha.2 l (ht.trans h₁)⟩
  intro i k hi hk hj
  obtain ⟨v,b,hv,hb,hb',hd⟩ := hr.ratios hl hi hk (.of_forall hj)
  refine ⟨v,b,hv,hb,hb',fun m => ?_⟩
  simpa only [Function.comp_apply,he] using hd.1 m

theorem Input.uniform (h : Input R s J test) :
    ∃ q ∈ Set.Ioc 1 s.q, ∃ K > (0:ℝ), ∀ᶠ i in atTop, ∀ V, test i V →
      ∀ k, s.t ≤ k → k ≤ J i → |(R i).coeff V k| ≤ K ∧ q^k * (R i).error V k ≤ K ∧
        ‖(R i).P k V‖ ≤ K * (R i).D k := by
  obtain ⟨q,hq,A,hA,ha⟩ := h.error
  let d := rate s q hq.1
  have hp := d.A_pos
  have hs := d.start_pos
  refine ⟨q,hq,A + (d.A*A + d.start),by positivity,?_⟩
  filter_upwards [ha,h.history,h.norm] with i hi hh hn V hv k ht hk
  have hc := Line.Input.coeff_bound (s := d) hh (hn V hv) hA (hi V hv) ht hk
  have he := hi V hv k ht hk
  refine ⟨hc.trans (le_add_of_nonneg_left hA.le), he.trans (le_add_of_nonneg_right
    (by positivity)),((R i).projection_le _ (hh.positive ht hk)).trans ?_⟩
  have hb := (le_mul_of_one_le_left ((R i).error_nonneg V k)
    (one_le_pow₀ hq.1.le)).trans he
  exact mul_le_mul_of_nonneg_right (add_le_add hb hc) (norm_nonneg _)

theorem Input.projection (h : Input R s J test) :
    ∃ K > (0:ℝ), ∀ᶠ i in atTop, ∀ V, test i V →
      ∀ k, s.t ≤ k → k ≤ J i → ‖(R i).P k V‖ ≤ K * (R i).D k := by
  obtain ⟨_,_,K,hK,h⟩ := h.uniform
  exact ⟨K,hK,h.mono fun _ hi V hV k ht hk => (hi V hV k ht hk).2.2⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Gap
