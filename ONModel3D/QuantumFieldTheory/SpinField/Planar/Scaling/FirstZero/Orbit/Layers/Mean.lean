module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Fan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Mean.Error

/-! The selected stage is shared by all returning radii. The diagonal
of the quadratic average has weight equal to the reciprocal cardinality. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Cycle

open Collision Filter
open Cloud (Stage)
open Lower (mean mean_close mean_close_except)
open scoped Topology

variable (q : Cycle)

theorem spread_card_pos : ∀ᶠ p in q.spread, 0 < p.1.card :=
  (q.tendsto_card.comp q.spread_fst).eventually (eventually_gt_atTop 0)

theorem spread_all {P : ℝ → Stage → Prop} (hp : ∀ᶠ p in q.phase, P p.1 p.2) :
    ∀ᶠ p in q.spread, ∀ r ∈ p.1, P r p.2 := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [q.fan_all (P := fun r => ∀ᶠ a in (stage q.main : Filter Stage), P r a) hp] with B hB
  exact (eventually_all_finset B).mpr hB

theorem spread_pairs {P : ℝ → ℝ → Stage → Prop} (hp : ∀ᶠ p in q.double, P p.1 p.2.1 p.2.2) :
    ∀ᶠ p in q.spread, ∀ s ∈ p.1, ∀ r ∈ p.1, r < s → P s r p.2 := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [q.fan_pairs (P := fun s r => ∀ᶠ a in (stage q.main : Filter Stage), P s r a) hp]
    with B hB
  refine (eventually_all_finset B).mpr fun s hs =>
    (eventually_all_finset B).mpr fun r hr => ?_
  by_cases he : r < s
  · exact (hB s hs r hr he).mono fun _ ha _ => ha
  exact Eventually.of_forall fun _ h => (he h).elim

theorem mean_limit {F : ℝ → Stage → ℝ} {c : ℝ}
    (hf : Tendsto (fun p => F p.1 p.2) q.phase (𝓝 c)) :
    Tendsto (fun p => mean p.1 (fun r => F r p.2)) q.spread (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hs := q.spread_all (P := fun r a => dist (F r a) c < ε/2)
    (Metric.tendsto_nhds.mp hf _ (half_pos hε))
  filter_upwards [q.spread_card_pos, hs] with p hp hb
  rw [Real.dist_eq]
  refine (mean_close hp ?_).trans_lt (half_lt_self hε)
  intro r hr
  simpa only [Real.dist_eq] using (hb r hr).le

theorem quadratic_limit {F : ℝ → ℝ → Stage → ℝ} {c : ℝ}
    (hd : ∃ C : ℝ, ∀ᶠ p in q.phase, |F p.1 p.1 p.2| ≤ C)
    (hf : Tendsto (fun p => F p.1 p.2.1 p.2.2) q.double (𝓝 c))
    (hg : Tendsto (fun p => F p.2.1 p.1 p.2.2) q.double (𝓝 c)) :
    Tendsto (fun p => mean p.1 (fun s => mean p.1 (fun r => F s r p.2))) q.spread (𝓝 c) := by
  obtain ⟨C, hC⟩ := hd
  have hd' := q.spread_all (P := fun s a => |F s s a| ≤ C) hC
  have ht : Tendsto (fun p => (C + |c|) / p.1.card) q.spread (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (C + |c|)).comp (q.tendsto_card.comp q.spread_fst)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hpair := q.spread_pairs (P := fun s r a => dist (F s r a) c < ε/2 ∧ dist (F r s a) c < ε/2)
    ((Metric.tendsto_nhds.mp hf _ (half_pos hε)).and (Metric.tendsto_nhds.mp hg _ (half_pos hε)))
  filter_upwards [q.spread_card_pos, hd', hpair, ht.eventually_lt_const (half_pos hε)]
    with p hp hb he hsmall
  rw [Real.dist_eq]
  refine (mean_close (ε := ε/2 + (C + |c|) / p.1.card) hp ?_).trans_lt
    ((add_lt_add_right hsmall (ε/2)).trans_eq (add_halves ε))
  intro s hs
  refine mean_close_except hs (half_pos hε).le (hb s hs) fun r hr hrs => ?_
  rcases lt_or_gt_of_ne hrs with h | h
  · simpa only [Real.dist_eq] using (he s hs r hr h).1.le
  · simpa only [Real.dist_eq] using (he r hr s hs h).2.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Cycle
