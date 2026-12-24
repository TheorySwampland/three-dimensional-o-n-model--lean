module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Hull
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The displacement of the representatives, the radii and the reaches of a random
set with short paths have stretched exponential tails, road.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {D : Ω → Set Site}
  {C c : ℝ} {p : ℝ≥0∞} {x : Site}

/-- A random set with short paths, for a measure of mass at most p. -/
structure IsSparse (Q : Measure Ω) (D : Ω → Set Site) (p : ℝ≥0∞) (C c : ℝ) : Prop where
  finite : p ≠ ∞
  univ_le : Q Set.univ ≤ p
  short : IsShort Q D p C c

private theorem cover_le {X : Site → Set Ω} {S : Finset Site} {b : ℝ} (h : ∀ z ∈ S,
    Q (X z) ≤ p * ENNReal.ofReal b) :
    Q (⋃ z ∈ S, X z) ≤ p * ENNReal.ofReal (S.card * b) := by
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans_eq ?_)
  rw [nsmul_eq_mul, mul_left_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

private theorem one_bound {K : ℝ} (hK : 1 ≤ K) (h : Q Set.univ ≤ p) (X : Set Ω) (b : ℝ) :
    Q X ≤ p * ENNReal.ofReal (K * stretch b ((0:ℕ):ℝ)) := by
  refine (measure_mono (Set.subset_univ _)).trans (h.trans (le_mul_of_one_le_right' ?_))
  rw [Nat.cast_zero, stretch_zero, mul_one]
  exact ENNReal.one_le_ofReal.mpr hK

/-- The representative of a site is near, also when read backwards. -/
theorem exists_near (hC : 0 ≤ C) (hc : 0 < c) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {D : Ω → Set Site} {p : ℝ≥0∞},
      IsSparse Q D p C c → ∀ (x : Site) (l : ℕ),
        Q {ω | ∃ y, (y = x ∨ agent (D ω) y = x) ∧ (l:ℝ) ≤ dist y (agent (D ω) y)} ≤
          p * ENNReal.ofReal (K * stretch (c/2) l) := by
  obtain ⟨K, hK, h⟩ := exists_block_bound hC hc
  have he : 1 ≤ Real.exp (c/2 * (1:ℕ)) := Real.one_le_exp (by positivity)
  refine ⟨27 * K * Real.exp (c/2 * (1:ℕ)), by nlinarith only [hK, he], fun {Ω _ Q D p} hs x l => ?_⟩
  rcases l.eq_zero_or_pos with rfl | hl
  · exact one_bound (by nlinarith only [hK, he]) hs.univ_le _ _
  have hsub : ∀ᵐ ω ∂Q, ω ∈ {ω | ∃ y, (y = x ∨ agent (D ω) y = x) ∧
      (l:ℝ) ≤ dist y (agent (D ω) y)} → ω ∈ ⋃ z ∈ move x (box 1),
        {ω | ∃ y ∈ block (D ω) z, ∃ w ∈ block (D ω) z, ((l - 1 : ℕ):ℝ) ≤ dist y w} := by
    filter_upwards [ae_tame hC hc hs.finite hs.short] with ω ht
    rintro ⟨y, hy, hd⟩
    obtain ⟨z, hz, h1, h2, h3, h4, hyz⟩ := agent_far ht hl hd
    have hl' : ((l - 1 : ℕ):ℝ) ≤ dist y z := by
      rw [Nat.cast_sub hl, Nat.cast_one]
      linarith only [hyz]
    simp only [Set.mem_iUnion]
    rcases hy with rfl | rfl
    · exact ⟨y, Scalar.mem_cell_iff.mpr (by simp), y, h1, z, h2, hl'⟩
    · exact ⟨z, Scalar.mem_cell_iff.mpr (by simpa using hz), y, h3, z, h4, hl'⟩
  refine (measure_mono_ae hsub).trans ((cover_le (b := K * stretch (c/2) ((l-1:ℕ):ℝ))
    fun z _ => h hs.finite hs.univ_le hs.short z (l-1)).trans
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _))
  rw [move, Finset.card_map, Pressure.box_card]
  have := mul_le_mul_of_nonneg_left (stretch_sub (half_pos hc).le l 1)
    (by linarith only [hK] : (0:ℝ) ≤ 27 * K)
  push_cast at this ⊢
  linarith only [this]

/-- The radius around a site is rarely large. -/
theorem exists_radius (hC : 0 ≤ C) (hc : 0 < c) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {D : Ω → Set Site} {p : ℝ≥0∞},
      IsSparse Q D p C c → ∀ (x : Site) (l : ℕ),
        Q {ω | l < radius (D ω) x} ≤ p * ENNReal.ofReal (K * stretch (c/2) l) := by
  obtain ⟨K, hK, h⟩ := exists_block_bound hC hc
  have he : 1 ≤ Real.exp (c/2 * (2:ℕ)) := Real.one_le_exp (by positivity)
  refine ⟨125 * K * Real.exp (c/2 * (2:ℕ)), by nlinarith only [hK, he], fun {Ω _ Q D p} hs x l => ?_⟩
  have hsub : {ω | l < radius (D ω) x} ⊆ ⋃ z ∈ move x (box 2),
      {ω | ∃ y ∈ block (D ω) z, ∃ w ∈ block (D ω) z, ((l - 2 : ℕ):ℝ) ≤ dist y w} := by
    intro ω hω
    have hn := Nat.notMem_of_lt_sInf hω
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hn
    obtain ⟨a, ha, ⟨y, hy, hxy⟩, z, hz, hxz⟩ := hn
    simp only [Set.mem_iUnion]
    refine ⟨y, Scalar.mem_cell_iff.mpr ?_, y, ⟨a, ha, hy, hy⟩, z, ⟨a, ha, hy, hz⟩, ?_⟩
    · rw [dist_comm]
      simpa using hxy
    · have h1 := dist_triangle x y z
      rcases le_total 2 l with h2 | h2
      · rw [Nat.cast_sub h2]
        push_cast
        linarith only [h1, hxz, hxy]
      · rw [Nat.sub_eq_zero_of_le h2, Nat.cast_zero]
        exact dist_nonneg
  refine (measure_mono hsub).trans ((cover_le (b := K * stretch (c/2) ((l-2:ℕ):ℝ))
    fun z _ => h hs.finite hs.univ_le hs.short z (l-2)).trans
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _))
  rw [move, Finset.card_map, Pressure.box_card]
  have := mul_le_mul_of_nonneg_left (stretch_sub (half_pos hc).le l 2)
    (by linarith only [hK] : (0:ℝ) ≤ 125 * K)
  push_cast at this ⊢
  linarith only [this]

/-- The reach of a site exists almost surely and is rarely large. -/
theorem exists_reach (hC : 0 ≤ C) (hc : 0 < c) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {D : Ω → Set Site} {p : ℝ≥0∞},
      IsSparse Q D p C c → ∀ x : Site, (∀ᵐ ω ∂Q, HasReach (D ω) x) ∧
        ∀ l : ℕ, Q {ω | l < reach (D ω) x} ≤ p * ENNReal.ofReal (K * stretch (c/4) l) := by
  obtain ⟨K, hK, h⟩ := exists_radius hC hc
  obtain ⟨K', hK', hp⟩ := exists_stretch_pow (half_pos hc) 3
  have hKK : 1 ≤ K * K' := one_le_mul_of_one_le_of_one_le hK hK'
  refine ⟨343 * (K * K'), by linarith only [hKK], fun {Ω _ Q D p} hs x => ?_⟩
  have key (l : ℕ) : Q {ω | ¬ ∀ z, dist x z ≤ (l + 2 : ℕ) → radius (D ω) z ≤ l} ≤
      p * ENNReal.ofReal (343 * (K * K') * stretch (c/4) l) := by
    rcases l.eq_zero_or_pos with rfl | hl
    · exact one_bound (by linarith only [hKK]) hs.univ_le _ _
    have hsub : {ω | ¬ ∀ z, dist x z ≤ (l + 2 : ℕ) → radius (D ω) z ≤ l} ⊆
        ⋃ z ∈ move x (box (l+2)), {ω | l < radius (D ω) z} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨z, hz, hl⟩ := hω
      simp only [Set.mem_iUnion]
      exact ⟨z, Scalar.mem_cell_iff.mpr (by rwa [dist_comm]), hl⟩
    refine (measure_mono hsub).trans ((cover_le fun z _ => h hs z l).trans
        (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _))
    rw [move, Finset.card_map, Pressure.box_card]
    have h1 : (1:ℝ) ≤ l := by exact_mod_cast hl
    have h2 : ((((2 * (l + 2) + 1) ^ 3 : ℕ)) : ℝ) ≤ 343 * (l:ℝ) ^ 3 := by
      push_cast
      calc _ ≤ (7 * (l:ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [h1]) 3
        _ = _ := by ring
    have h3 := hp l (Nat.cast_nonneg l)
    rw [show c/2/2 = c/4 by ring] at h3
    calc
      _ ≤ 343 * (l:ℝ) ^ 3 * (K * stretch (c/2) l) := mul_le_mul_of_nonneg_right h2
        (mul_nonneg (by linarith only [hK]) (stretch_pos _ _).le)
      _ = 343 * K * ((l:ℝ) ^ 3 * stretch (c/2) l) := by ring
      _ ≤ 343 * K * (K' * stretch (c/4) l) :=
        mul_le_mul_of_nonneg_left h3 (by linarith only [hK])
      _ = _ := by ring
  refine ⟨?_, fun l => (measure_mono fun ω hω => Nat.notMem_of_lt_sInf hω).trans (key l)⟩
  have h0 := null_of_stretch (C := 343 * (K * K'))
    (X := fun ω => ¬ HasReach (D ω) x) hs.finite (by positivity : 0 < c/4) fun l _ =>
      (measure_mono (show {ω | ¬ HasReach (D ω) x} ⊆
        {ω | ¬ ∀ z, dist x z ≤ (l + 2 : ℕ) → radius (D ω) z ≤ l} from
          fun ω hω hl => hω ⟨l, hl⟩)).trans (key l)
  filter_upwards [h0] with ω hω
  exact not_not.mp hω

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
