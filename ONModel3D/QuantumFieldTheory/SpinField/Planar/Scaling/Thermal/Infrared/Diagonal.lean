module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Projection
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Choose

/-! Double diagonal in Ir4 (3). At each physical row choose a mesh
realizing the doubled wall limsup *after* normalization. Both exterior
words and a growing finite list of backward walls use this very mesh. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter
open scoped Topology

variable {L : ℕ → Row} {G : ℝ → ℝ} {H A : Dipole} {P : FieldLaw 2} {D : ℝ}

/-- One mesh can retain arbitrary additional eventual tests `p`. -/
theorem Initial.select (h : Initial L G H D) (hl : HasFieldLimit atTop (fun i => (L i).field) P)
    (A : Dipole) {r s z ε : ℝ} (hr : 1 ≤ r) (hz : 0 < z) (hε : 0 < ε)
    (k : ℕ) {p : ℕ → Prop} (hp : ∀ᶠ i in atTop, p i) :
    ∃ i ≥ k, p i ∧
      |z * covariance (L i).field G H A r s - z * covariance P G H A r s| < ε ∧
      |z * covariance (L i).field G H A r (2*s) - z * covariance P G H A r (2*s)| < ε ∧
      (r ≤ 2*s → |z * (L i).cost G H r (2*s) - z * wallCost L G H r (2*s)| < ε) ∧
      ∀ j ≤ k, r ≤ (2^j : ℝ)⁻¹ * s → z * (L i).cost G H r ((2^j : ℝ)⁻¹ * s) <
        z * wallCost L G H r ((2^j : ℝ)⁻¹ * s) + ε := by
  have test (t : ℝ) : ∀ᶠ i in atTop,
      |z * covariance (L i).field G H A r t - z * covariance P G H A r t| < ε := by
    simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.mp ((tendsto_covariance hl G H A r t).const_mul z) ε hε
  have upper (t : ℝ) : ∀ᶠ i in atTop, r ≤ t →
      z * (L i).cost G H r t < z * wallCost L G H r t + ε := by
    by_cases ht : r ≤ t
    · have hu := lt_add_of_pos_right (z * wallCost L G H r t) hε
      conv_lhs at hu => rw [← h.limsup_cost hr ht hz.le]
      exact (eventually_lt_of_limsup_lt hu (h.bounded hr ht hz.le)).mono fun _ hi _ => hi
    exact Eventually.of_forall fun _ he => (ht he).elim
  have back : ∀ᶠ i in atTop, ∀ j ∈ Set.Iic k, r ≤ (2^j : ℝ)⁻¹ * s →
      z * (L i).cost G H r ((2^j : ℝ)⁻¹ * s) < z * wallCost L G H r ((2^j : ℝ)⁻¹ * s) + ε :=
    (eventually_all_finite (Set.finite_Iic k)).mpr fun _ _ => upper _
  have low : ∃ᶠ i in atTop, r ≤ 2*s →
      z * wallCost L G H r (2*s) - ε < z * (L i).cost G H r (2*s) := by
    by_cases hs : r ≤ 2*s
    · have hu := sub_lt_self (z * wallCost L G H r (2*s)) hε
      conv_rhs at hu => rw [← h.limsup_cost hr hs hz.le]
      have hn : ∀ᶠ i in atTop, 0 ≤ z * (L i).cost G H r (2*s) :=
        Eventually.of_forall fun i => mul_nonneg hz.le ((L i).cost_nonneg ..)
      exact (frequently_lt_of_lt_limsup (isBoundedUnder_of_eventually_ge hn).isCoboundedUnder_le
        hu).mono fun _ hi _ => hi
    exact Frequently.of_forall fun _ he => (hs he).elim
  obtain ⟨i, hi, hk, hp', hs, ht, hu, hb⟩ := (low.and_eventually ((eventually_ge_atTop k).and
    (hp.and ((test s).and ((test (2*s)).and ((upper (2*s)).and back)))))).exists
  refine ⟨i, hk, hp', hs, ht, fun h' => abs_lt.mpr ?_, hb⟩
  constructor <;> linarith only [hi h', hu h']

/-- The finer row `v i` retains the whole-lattice word readings and
attains the worst doubled free-wall cost. -/
structure Diagonal (L : ℕ → Row) (P : FieldLaw 2) (G : ℝ → ℝ) (H A : Dipole)
    (r S z : ℕ → ℝ) (p : ℝ) (v : ℕ → ℕ) : Prop where
  large : Tendsto v atTop atTop
  here : Tendsto (fun i => z i * covariance (L (v i)).field G H A (r i) (S i) -
    z i * covariance P G H A (r i) (S i)) atTop (𝓝 0)
  twice : Tendsto (fun i => z i * covariance (L (v i)).field G H A (r i) (2*S i) -
    z i * covariance P G H A (r i) (2*S i)) atTop (𝓝 0)
  worst : Tendsto (fun i => z i * (L (v i)).cost G H (r i) (2*S i) -
    z i * wallCost L G H (r i) (2*S i)) atTop (𝓝 0)
  back : ∀ (j : ℕ) (b : ℝ), ((2 : ℝ)^j)^p < b →
    ∀ᶠ i in atTop, z i * (L (v i)).cost G H (r i) (((2:ℝ)^j)⁻¹ * S i) < b

private theorem vanish {f : ℕ → ℝ} (h : ∀ᶠ i in atTop, |f i| < 1 / ((i : ℝ) + 1)) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq, sub_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (h.mono fun _ hi => hi.le)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Simultaneous diagonalization with auxiliary tests chosen separately
on each row. In particular this can retain the first `i` magnetic tests
on row `i`, with any prescribed row-dependent accuracy. -/
theorem Initial.diagonal (h : Initial L G H D) (hl : HasFieldLimit atTop (fun i => (L i).field) P)
    (A : Dipole) {r S z : ℕ → ℝ} {p : ℝ}
    (hS : Tendsto S atTop atTop) (hx : Shrinks (wallCost L G H) p r S z)
    {good : ℕ → ℕ → Prop} (hg : ∀ i, ∀ᶠ n in atTop, good i n) :
    ∃ v : ℕ → ℕ, (∀ i, good i (v i)) ∧ Diagonal L P G H A r S z p v := by
  choose v hv hgood he ht hw hb using fun i =>
    h.select hl A (s := S i) (ε := 1 / ((i : ℝ) + 1)) (hx.inner i) (hx.positive i)
      (by positivity) i (hg i)
  have hsmall (t : ℝ) (ht : 0 < t) : ∀ᶠ i in atTop, r i ≤ t * S i := by
    filter_upwards [hS.eventually_gt_atTop 0, hx.support.eventually_lt_const ht] with i hi hu
    exact ((div_lt_iff₀ hi).mp hu).le
  refine ⟨v, hgood, tendsto_atTop_mono hv tendsto_id, vanish (Eventually.of_forall he),
    vanish (Eventually.of_forall ht),
    vanish ((hsmall 2 two_pos).mono fun i hi => hw i hi), ?_⟩
  intro j b hj
  obtain ⟨a, ha, hab⟩ := exists_between hj
  filter_upwards [eventually_ge_atTop j, hsmall ((2:ℝ)^j)⁻¹ (by positivity), hx.walls j a ha,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (sub_pos.mpr hab)]
    with i hi hs hu hε
  exact (hb i j hi hs).trans (by linarith only [hu, hε])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
