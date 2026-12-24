module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Extent
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Stretch
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Obstacle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! If long paths in a random set are rare, then all its components are finite,
only finitely many filled components contain a site, and a large filled block
around a site is rare, road.md (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open Filter MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {D : Ω → Set Site} {l : ℕ}
  {C c : ℝ} {p : ℝ≥0∞} {x : Site}

/-- Long paths of the random set have a stretched exponential tail at every site. -/
def IsShort (Q : Measure Ω) (D : Ω → Set Site) (p : ℝ≥0∞) (C c : ℝ) : Prop :=
  ∀ (x : Site) (l : ℕ), Q (far D x l) ≤ p * ENNReal.ofReal (C * stretch c l)

/-- The event of a filled component around x with diameter at least l. -/
def wide (D : Ω → Set Site) (x : Site) (l : ℕ) : Set Ω :=
  {ω | ∃ a ∈ D ω, (cluster (D ω) a).Finite ∧ x ∈ hull (D ω) a ∧
    ∃ y ∈ hull (D ω) a, ∃ z ∈ hull (D ω) a, (l:ℝ) ≤ dist y z}

/-- Large filled components are rare. The constant depends on C and c only. -/
theorem exists_wide (hC : 0 ≤ C) (hc : 0 < c) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {D : Ω → Set Site} {p : ℝ≥0∞},
      IsShort Q D p C c → ∀ (x : Site) (l : ℕ), 0 < l →
        Q (wide D x l) ≤ p * ENNReal.ofReal (K * stretch (c/2) l) := by
  obtain ⟨K, hK, h⟩ := exists_stretch_pow hc 4
  refine ⟨max 1 (250 * C * K), le_max_left _ _, fun {Ω _ Q D p} hs x l hl => ?_⟩
  have hsub : wide D x l ⊆ ⋃ n : ℕ, ⋃ u ∈ move x (box (2*(2^n*l))), far D u (2^n*l) := by
    rintro ω ⟨a, ha, hf, hx, hd⟩
    obtain ⟨n, u, hu, v, h1, h2, h3⟩ := hull_obstacle_scale hf ha hx hl hd
    simp only [Set.mem_iUnion]
    refine ⟨n, u, Scalar.mem_cell_iff.mpr ?_, hu, v, h2, by push_cast; exact h3⟩
    rw [dist_comm]
    push_cast
    exact h1
  have hone (n : ℕ) : Q (⋃ u ∈ move x (box (2*(2^n*l))), far D u (2^n*l)) ≤
      p * ENNReal.ofReal (125 * C * K * stretch (c/2) l * (1/2) ^ n) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun u _ =>
      hs u (2^n*l)).trans ?_)
    rw [nsmul_eq_mul, move, Finset.card_map, Pressure.box_card, mul_left_comm,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    push_cast
    have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl
    have h2n : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    set s : ℝ := 2 ^ n * l with hsdef
    have hs1 : 1 ≤ s := one_le_mul_of_one_le_of_one_le h2n hl1
    have hs0 : 0 < s := one_pos.trans_le hs1
    have hsl : (l:ℝ) ≤ s := le_mul_of_one_le_left (by positivity) h2n
    have h1 : (2 * (2 * s) + 1) ^ 3 ≤ 125 * s ^ 3 := by
      calc _ ≤ (5 * s) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [hs1]) 3
        _ = _ := by ring
    have h2 : s ^ 3 * stretch c s ≤ K * stretch (c/2) l * (1/2) ^ n := by
      have h3 := h s hs0.le
      have h4 : s ^ 3 * stretch c s = (s ^ 4 * stretch c s) / s := by field_simp
      rw [h4, div_le_iff₀ hs0]
      refine h3.trans ((mul_le_mul_of_nonneg_left (stretch_anti (half_pos hc).le
        (Nat.cast_nonneg l) hsl) (by linarith only [hK])).trans ?_)
      have h5 : (1/2 : ℝ) ^ n * s = l := by
        rw [hsdef, ← mul_assoc, ← mul_pow]
        norm_num
      rw [mul_assoc _ ((1/2 : ℝ) ^ n), h5]
      exact le_mul_of_one_le_right (mul_nonneg (by linarith only [hK]) (stretch_pos _ _).le) hl1
    calc
      _ ≤ 125 * s ^ 3 * (C * stretch c s) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg hC (stretch_pos _ _).le)
      _ = 125 * C * (s ^ 3 * stretch c s) := by ring
      _ ≤ 125 * C * (K * stretch (c/2) l * (1/2) ^ n) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans
    ((tsum_le_tsum hone).trans ?_))
  have hB : 0 ≤ 125 * C * K * stretch (c/2) l :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith only [hK])) (stretch_pos _ _).le
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (le_max_right 1 (250*C*K))
    (stretch_pos (c/2) l).le)

/-- An event contained in rare events of every scale is null. -/
theorem null_of_stretch {X : Ω → Prop} (hp : p ≠ ∞) (hc : 0 < c)
    (h : ∀ l : ℕ, 0 < l → Q {ω | X ω} ≤ p * ENNReal.ofReal (C * stretch c l)) :
    ∀ᵐ ω ∂Q, ¬ X ω := by
  have ht : Tendsto (fun l : ℕ => p * ENNReal.ofReal (C * stretch c l)) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal ((tendsto_stretch hc).const_mul C)
    rw [mul_zero, ENNReal.ofReal_zero] at h1
    have h2 := ENNReal.Tendsto.const_mul h1 (.inr hp)
    rwa [mul_zero] at h2
  have h0 : Q {ω | X ω} = 0 := le_antisymm (ge_of_tendsto ht
    ((eventually_gt_atTop 0).mono h)) (zero_le)
  rw [ae_iff]
  simpa using h0

/-- Almost surely all filled components are finite and locally finite. -/
theorem ae_tame (hC : 0 ≤ C) (hc : 0 < c) (hp : p ≠ ∞) (h : IsShort Q D p C c) :
    ∀ᵐ ω ∂Q, Tame (D ω) := by
  obtain ⟨K, _, hK⟩ := exists_wide hC hc
  have h1 : ∀ᵐ ω ∂Q, ∀ a, ¬ (a ∈ D ω ∧ (cluster (D ω) a).Infinite) := by
    refine ae_all_iff.mpr fun a => null_of_stretch (C := C) hp hc fun l _ => ?_
    refine (measure_mono ?_).trans (h a l)
    rintro ω ⟨ha, hi⟩
    refine ⟨ha, by_contra fun hn => ?_⟩
    push Not at hn
    refine hi ((Finset.finite_toSet (move a (box l))).subset fun y hy => ?_)
    refine Scalar.mem_cell_iff.mpr ?_
    rw [dist_comm]
    exact (hn y hy).le
  have h2 : ∀ᵐ ω ∂Q, ∀ x, ¬ ∀ l : ℕ, 0 < l → ω ∈ wide D x l :=
    ae_all_iff.mpr fun x => null_of_stretch (C := K)
      (X := fun ω => ∀ l : ℕ, 0 < l → ω ∈ wide D x l) hp (half_pos hc) fun l hl =>
        (measure_mono (show {ω | ∀ l : ℕ, 0 < l → ω ∈ wide D x l} ⊆ wide D x l from
          fun ω hω => hω l hl)).trans (hK h x l hl)
  filter_upwards [h1, h2] with ω h1 h2
  have hf : ∀ a ∈ D ω, (cluster (D ω) a).Finite := fun a ha =>
    Set.not_infinite.mp fun hi => h1 a ⟨ha, hi⟩
  refine ⟨hf, fun x => ?_⟩
  have := h2 x
  push Not at this
  obtain ⟨l, _, hl⟩ := this
  refine ((Finset.finite_toSet (move x (box l))).finite_subsets).subset ?_
  rintro B ⟨hx, a, ha, rfl⟩ y hy
  refine Scalar.mem_cell_iff.mpr ?_
  by_contra hn
  exact hl ⟨a, ha, hf a ha, hx, y, hy, x, hx, (not_le.mp hn).le⟩

/-- A block around x of diameter at least l is rare. -/
theorem exists_block_bound (hC : 0 ≤ C) (hc : 0 < c) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {D : Ω → Set Site} {p : ℝ≥0∞},
      p ≠ ∞ → Q Set.univ ≤ p → IsShort Q D p C c → ∀ (x : Site) (l : ℕ),
        Q {ω | ∃ y ∈ block (D ω) x, ∃ z ∈ block (D ω) x, (l:ℝ) ≤ dist y z} ≤
          p * ENNReal.ofReal (K * stretch (c/2) l) := by
  obtain ⟨K, hK, h⟩ := exists_wide hC hc
  refine ⟨K, hK, fun {Ω _ Q D p} hp hQ hs x l => ?_⟩
  rcases l.eq_zero_or_pos with rfl | hl
  · refine (measure_mono (Set.subset_univ _)).trans (hQ.trans (le_mul_of_one_le_right' ?_))
    rw [stretch, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero, neg_zero, Real.exp_zero,
      mul_one]
    exact ENNReal.one_le_ofReal.mpr hK
  · refine (measure_mono_ae ?_).trans (h hs x l hl)
    filter_upwards [ae_tame hC hc hp hs] with ω ht
    rintro ⟨y, ⟨a, ha, hxa, hy⟩, z, ⟨b, hb, hxb, hz⟩, hd⟩
    rcases hull_nested (D ω) a b with h | h | h
    · exact ⟨b, hb, ht.finite b hb, hxb, y, h hy, z, hz, hd⟩
    · exact ⟨a, ha, ht.finite a ha, hxa, y, hy, z, h hz, hd⟩
    · exact (Set.disjoint_left.mp h hxa hxb).elim

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
