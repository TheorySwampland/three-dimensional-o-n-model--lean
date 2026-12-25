module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Grid
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Total

/-! The cells away from the ends of all tubes: every point of them is deep in every tube, and
the other cells have a small share, decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset
open Mass (Space)
open scoped Classical

variable {ι : Type} {g₀ g₁ g h : ℕ} {q : ι → ℕ} {U : Finset Cell} {x p : Cell} {y : Space}

/-- The cell is away from the ends of the tube of scale `c`. -/
def Away (h g₁ c : ℕ) (p : Cell) : Prop :=
  2 ^ (g₁ - c - h) ≤ p 2 % 2 ^ (g₁ - c) ∧ p 2 % 2 ^ (g₁ - c) + 1 + 2 ^ (g₁ - c - h) ≤ 2 ^ (g₁ - c)

/-- The cells of level `g₁` in `U` away from the ends of all tubes. -/
def deep_cells (h g₀ g₁ : ℕ) (q : ι → ℕ) (U : Finset Cell) : Finset Cell :=
  (refine_cells g₀ g₁ U).filter fun p => ∀ i, Away h g₁ (q i) p

theorem mem_deep_cells : p ∈ deep_cells h g₀ g₁ q U ↔
    p ∈ refine_cells g₀ g₁ U ∧ ∀ i, Away h g₁ (q i) p := mem_filter

theorem corner_two (g c : ℕ) (x : Cell) :
    corner g c x 2 = side g * ((x 2 - x 2 % 2 ^ (g - c) : ℤ) : ℝ) := by
  have h1 : x 2 / (2 ^ (g - c) : ℤ) * 2 ^ (g - c) = x 2 - x 2 % 2 ^ (g - c) := by
    have := Int.emod_add_ediv_mul (x 2) (2 ^ (g - c))
    linarith
  rw [corner, extent, ite_eq_left rfl]
  push_cast [← h1]
  rfl

theorem length_side {c : ℕ} (hc : c ≤ g) : length c = side g * 2 ^ (g - c) := by
  rw [side_split hc]; rfl

/-- The points of the cells away from the ends are deep. -/
theorem deep_of_away (hg : g₁ ≤ g) (hq : ∀ i, q i + h ≤ g₁ ∧ 2 * q i ≤ g) (hp : ∀ i, Away h g₁ (q i) p)
    (hx : x ∈ parts g₁ g p) (hy : y ∈ room g x) : Deep h g q x y := fun i => by
  have hs := side_pos g
  refine ⟨room_stick (hq i).2 self_mem_tube hy, ?_⟩
  have h1 := mem_Ico.mp (Fintype.mem_piFinset.mp hx 2)
  have h2 : side g * x 2 ≤ y 2 ∧ y 2 ≤ side g * x 2 + side g := hy 2
  obtain ⟨h3, h4⟩ := hp i
  have hqi := (hq i).1
  -- the residue at the finer level
  set N : ℤ := 2 ^ (g - g₁) with hN
  set n : ℤ := 2 ^ (g₁ - q i) with hn
  set m : ℤ := 2 ^ (g₁ - q i - h) with hm
  have hN0 : 0 < N := by positivity
  have hn0 : 0 < n := by positivity
  have hNn : (2 : ℤ) ^ (g - q i) = N * n := by rw [hN, hn, ← pow_add]; congr 1; omega
  have hNm : (2 : ℤ) ^ (g - q i - h) = N * m := by rw [hN, hm, ← pow_add]; congr 1; omega
  have h5 : p 2 % n + n * (p 2 / n) = p 2 := Int.emod_add_mul_ediv _ _
  have h6 : x 2 % (N * n) = x 2 - N * n * (p 2 / n) := by
    have h7 := Int.emod_nonneg (p 2) hn0.ne'
    have h8 := Int.emod_lt_of_pos (p 2) hn0
    have h9 : x 2 / (N * n) = p 2 / n := by
      rw [Int.ediv_eq_iff_of_pos (by positivity)]
      constructor <;> nlinarith
    have := Int.emod_add_mul_ediv (x 2) (N * n)
    rw [h9] at this
    linarith
  have h7 : N * m ≤ x 2 % (N * n) := by rw [h6]; nlinarith
  have h8 : x 2 % (N * n) + 1 + N * m ≤ N * n := by rw [h6]; nlinarith
  have hlen : (1 / 2 : ℝ) ^ h * length (q i) = side g * ((N * m : ℤ) : ℝ) := by
    have h9 : (1 / 2 : ℝ) ^ h * length (q i) = length (q i + h) := by rw [length, length, pow_add]; ring
    rw [h9, length_side (g := g) (by omega), ← hNm]
    have : g - (q i + h) = g - q i - h := by omega
    push_cast
    rw [this]
  have hlen' : length (q i) = side g * ((N * n : ℤ) : ℝ) := by
    rw [length_side (g := g) (by omega), ← hNn]; push_cast; rfl
  rw [corner_two, hNn, hlen, hlen']
  have h7' : ((N * m : ℤ) : ℝ) ≤ (x 2 % (N * n) : ℤ) := by exact_mod_cast h7
  have h8' : ((x 2 % (N * n) : ℤ) : ℝ) + 1 + (N * m : ℤ) ≤ (N * n : ℤ) := by exact_mod_cast h8
  have h9 := mul_le_mul_of_nonneg_left h7' hs.le
  have h10 := mul_le_mul_of_nonneg_left h8' hs.le
  push_cast at h9 h10 ⊢
  constructor
  · nlinarith [h2.1]
  · nlinarith [h2.2]

/-- The share of the residues near the ends. -/
theorem card_ends {L n m : ℕ} (hn : 0 < n) (hL : n ∣ L) (a : ℤ) (ha : (n : ℤ) ∣ a) :
    ((Ico a (a + L)).filter fun s => ¬ ((m : ℤ) ≤ s % n ∧ s % n + 1 + m ≤ n)).card ≤ L / n * (2 * m) := by
  obtain ⟨c, rfl⟩ := hL
  obtain ⟨d, rfl⟩ := ha
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  rw [Nat.mul_div_cancel_left _ hn]
  have h1 : ((Ico ((n : ℤ) * d) (n * d + (n * c : ℕ))).filter fun s =>
      ¬ ((m : ℤ) ≤ s % n ∧ s % n + 1 + m ≤ n)) ⊆
      ((Ico d (d + c)) ×ˢ (Ico (0 : ℤ) m ∪ Ico ((n : ℤ) - m) n)).image fun t => (n : ℤ) * t.1 + t.2 := by
    intro s hs
    obtain ⟨h2, h3⟩ := mem_filter.mp hs
    obtain ⟨h4, h5⟩ := mem_Ico.mp h2
    push_cast at h5
    have h6 := Int.emod_nonneg s hn0.ne'
    have h7 := Int.emod_lt_of_pos s hn0
    have h8 := Int.emod_add_mul_ediv s n
    refine mem_image.mpr ⟨(s / n, s % n), mem_product.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩, by
      dsimp only; linarith⟩
    · refine Int.lt_add_one_iff.mp (lt_of_mul_lt_mul_left (a := (n : ℤ)) ?_ hn0.le)
      linarith
    · refine lt_of_mul_lt_mul_left (a := (n : ℤ)) ?_ hn0.le
      linarith
    · dsimp only
      rw [mem_union, mem_Ico, mem_Ico]
      by_contra h9
      exact h3 ⟨by omega, by omega⟩
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  rw [card_product]
  refine Nat.mul_le_mul (by simp) ((card_union_le _ _).trans ?_)
  simp
  omega

/-- The cells near the ends of a tube have a small share. -/
theorem card_shallow [Fintype ι] (hq : ∀ i, g₀ ≤ q i ∧ q i + h ≤ g₁) :
    ((refine_cells g₀ g₁ U \ deep_cells h g₀ g₁ q U).card : ℝ) ≤
      2 * Fintype.card ι * (1 / 2) ^ h * (refine_cells g₀ g₁ U).card := by
  have h1 : refine_cells g₀ g₁ U \ deep_cells h g₀ g₁ q U ⊆ univ.biUnion fun i : ι => U.biUnion fun p =>
      (parts g₀ g₁ p).filter fun x => ¬ Away h g₁ (q i) x := fun x hx => by
    obtain ⟨h2, h3⟩ := mem_sdiff.mp hx
    obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp h2
    have h4 : ¬ ∀ i, Away h g₁ (q i) x := fun h' => h3 (mem_deep_cells.mpr ⟨h2, h'⟩)
    push Not at h4
    obtain ⟨i, hi⟩ := h4
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hxp, hi⟩⟩⟩
  have h2 (i : ι) (p : Cell) : (((parts g₀ g₁ p).filter fun x => ¬ Away h g₁ (q i) x).card : ℝ) ≤
      2 * (1 / 2) ^ h * (parts g₀ g₁ p).card := by
    set L := 2 ^ (g₁ - g₀) with hL
    set n := 2 ^ (g₁ - q i) with hn
    set m := 2 ^ (g₁ - q i - h) with hm
    have hnL : n ∣ L := pow_dvd_pow 2 (by have := (hq i).1; omega)
    have h3 : (parts g₀ g₁ p).filter (fun x => ¬ Away h g₁ (q i) x) = Fintype.piFinset fun k =>
        if k = 2 then (Ico (p 2 * L) (p 2 * L + L)).filter
          (fun s => ¬ ((m : ℤ) ≤ s % n ∧ s % n + 1 + m ≤ n)) else Ico (p k * L) (p k * L + L) := by
      ext x
      rw [mem_filter, parts, Fintype.mem_piFinset, Fintype.mem_piFinset]
      constructor
      · rintro ⟨h4, h5⟩ k
        by_cases hk : k = 2
        · subst hk
          rw [ite_eq_left rfl, mem_filter]
          exact ⟨by simpa [hL] using h4 2, by simpa [Away, hn, hm] using h5⟩
        · rw [ite_eq_right hk]; simpa [hL] using h4 k
      · intro h4
        refine ⟨fun k => ?_, ?_⟩
        · by_cases hk : k = 2
          · subst hk
            have := h4 2
            rw [ite_eq_left rfl, mem_filter] at this
            simpa [hL] using this.1
          · have := h4 k
            rw [ite_eq_right hk] at this
            simpa [hL] using this
        · have := h4 2
          rw [ite_eq_left rfl, mem_filter] at this
          simpa [Away, hn, hm] using this.2
    have h4 := card_ends (m := m) (L := L) (by positivity : 0 < n) hnL (p 2 * L)
      ((Int.natCast_dvd_natCast.mpr hnL).mul_left _)
    have h5 : L / n * (2 * m) * 2 ^ h = 2 * L := by
      have h6 : m * 2 ^ h = n := by rw [hm, hn, ← pow_add]; congr 1; have := (hq i).2; omega
      calc _ = 2 * (L / n * (m * 2 ^ h)) := by ring
        _ = _ := by rw [h6, Nat.div_mul_cancel hnL]
    have h6 : ((L / n * (2 * m) : ℕ) : ℝ) = 2 * (1 / 2) ^ h * L := by
      have h7 : ((L / n * (2 * m) : ℕ) : ℝ) * 2 ^ h = 2 * L := by exact_mod_cast h5
      rw [one_div, inv_pow]
      field_simp
      linarith
    rw [h3, Fintype.card_piFinset, Fin.prod_univ_three, card_parts]
    have h01 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    rw [ite_eq_right h01, ite_eq_right h12, ite_eq_left rfl]
    simp only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
    push_cast
    have h7 : (((Ico (p 2 * (L : ℤ)) (p 2 * L + L)).filter
      (fun s => ¬ ((m : ℤ) ≤ s % n ∧ s % n + 1 + m ≤ n))).card : ℝ) ≤ 2 * (1 / 2) ^ h * L := by
      rw [← h6]; exact_mod_cast h4
    have h8 : (2 : ℝ) ^ (g₁ - g₀) = L := by rw [hL]; push_cast; rfl
    rw [h8]
    calc (L : ℝ) * L * _ ≤ L * L * (2 * (1 / 2) ^ h * L) := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = _ := by ring
  have h3 : ((refine_cells g₀ g₁ U).card : ℝ) = ∑ p ∈ U, ((parts g₀ g₁ p).card : ℝ) := by
    rw [refine_cells, card_biUnion fun _ _ _ _ h => parts_disjoint h, Nat.cast_sum]
  calc _ ≤ ∑ _i : ι, ∑ p ∈ U, 2 * (1 / 2) ^ h * ((parts g₀ g₁ p).card : ℝ) := by
        refine (Nat.cast_le (α := ℝ) |>.mpr ((card_le_card h1).trans (card_biUnion_le.trans
          (sum_le_sum fun _ _ => card_biUnion_le)))).trans ?_
        push_cast
        exact sum_le_sum fun i _ => sum_le_sum fun p _ => h2 i p
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← h3]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
