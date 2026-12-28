module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-! A fixed pair of dyadic magnifications. Take a subsequence realizing
the outer continuum limsup, then choose one lattice row for each radius.
The inner wall only requires an upper estimate on that diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter
open scoped Topology

/-- Cost of the fourfold free prediction with the moving inner radius
as the unit. -/
def front (L : ℕ → Row) (G : ℝ → ℝ) (H : Dipole) (S : ℕ → ℝ) (j i : ℕ) : ℝ :=
  (L i).cost G H (S i) (2^j * S i)

/-- Whole-lattice prediction for the same insertion. -/
def whole (L : ℕ → Row) (G : ℝ → ℝ) (H : Dipole) (S : ℕ → ℝ) (j i : ℕ) : ℝ :=
  fullPrediction (L i).β ((L i).radius (64 * (2^j * S i))) ((L i).probe G H (S i))

variable {L : ℕ → Row} {G : ℝ → ℝ} {H : Dipole} {D : ℝ} {S : ℕ → ℝ}

theorem WallBound.realize {m : ℝ → ℝ → ℝ} (h : WallBound m D)
    (hS : Tendsto S atTop atTop) (k : ℕ) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun i => m (S (φ i)) (2^k * S (φ i))) atTop (𝓝 (level m S k)) := by
  have hl := isBoundedUnder_of_eventually_ge ((h.row hS k).mono fun _ hi => hi.1)
  have hu := isBoundedUnder_of_eventually_le ((h.row hS k).mono fun _ hi => hi.2)
  obtain ⟨φ, hv, hφ⟩ := exists_seq_tendsto_limsup hl.isCoboundedUnder_le hu
  exact ⟨φ, hφ, hv⟩

private theorem Initial.choose_cost (h : Initial L G H D) {r : ℝ}
    (hr : 1 ≤ r) (j k : ℕ) {ε : ℝ} (hε : 0 < ε) {p : ℕ → Prop}
    (hp : ∀ᶠ i in atTop, p i) :
    ∃ i, p i ∧
      |(L i).cost G H r (2^k*r) - wallCost L G H r (2^k*r)| < ε ∧
      (L i).cost G H r (2^j*r) < wallCost L G H r (2^j*r) + ε := by
  have hb (n : ℕ) := isBoundedUnder_of_eventually_le (h.eventually_cost hr
    (show r ≤ 2^n*r from le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_pow₀ one_le_two)))
  have hn := isBoundedUnder_of_eventually_ge
    (Eventually.of_forall (f := atTop) fun i => (L i).cost_nonneg G H r (2^k*r))
  obtain ⟨φ, ht, hφ⟩ := exists_seq_tendsto_limsup hn.isCoboundedUnder_le (hb k)
  have hu := eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) (hb j)
  obtain ⟨i, ⟨hi, hj⟩, hk⟩ := ((hφ.eventually (hp.and hu)).and
    (Metric.tendsto_nhds.mp ht ε hε)).exists
  exact ⟨φ i, hi, by rwa [Real.dist_eq] at hk, hj⟩

/-- Preserve any extra tests that are eventually valid at each
fixed physical radius. -/
theorem Initial.fixed (h : Initial L G H D) (hS : Tendsto S atTop atTop) (j k : ℕ)
    {good : ℕ → ℕ → Prop} (hg : ∀ i, ∀ᶠ n in atTop, good i n) :
    ∃ v : ℕ → ℕ, (∀ i, good i (v i)) ∧ Tendsto v atTop atTop ∧
      Tendsto (fun i => front (L ∘ v) G H S k i - wallCost L G H (S i) (2^k * S i))
        atTop (𝓝 0) ∧
      ∀ b : ℝ, level (wallCost L G H) S j < b →
        ∀ᶠ i in atTop, front (L ∘ v) G H S j i < b := by
  let ε (i : ℕ) := 1 / ((i : ℝ) + 1)
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (i : ℕ) : ∃ n, (i ≤ n ∧ good i n) ∧ (1 ≤ S i →
      |(L n).cost G H (S i) (2^k*S i) - wallCost L G H (S i) (2^k*S i)| < ε i ∧
      (L n).cost G H (S i) (2^j*S i) < wallCost L G H (S i) (2^j*S i) + ε i) := by
    have hp := (eventually_ge_atTop i).and (hg i)
    by_cases hi : 1 ≤ S i
    · obtain ⟨n, hn, hu⟩ := h.choose_cost hi j k (by unfold ε; positivity : 0 < ε i) hp
      exact ⟨n, hn, fun _ => hu⟩
    obtain ⟨n, hn⟩ := hp.exists
    exact ⟨n, hn, fun hu => (hi hu).elim⟩
  choose v hv hu using he
  have hf := hS.eventually_ge_atTop 1
  refine ⟨v, fun i => (hv i).2, tendsto_atTop_mono (fun i => (hv i).1) tendsto_id,
    ?_, fun b hb => ?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, sub_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (hf.mono fun i hi => (hu i hi).1.le) ht
  · obtain ⟨a, ha, hab⟩ := exists_between hb
    have ha' := eventually_lt_of_limsup_lt ha (isBoundedUnder_of_eventually_le
      ((h.wall_bound.row hS j).mono fun _ hi => hi.2))
    filter_upwards [hf, ha', ht.eventually_lt_const (sub_pos.mpr hab)] with i hi ha'' hε
    exact (hu i hi).2.trans (by linarith only [ha'', hε])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
