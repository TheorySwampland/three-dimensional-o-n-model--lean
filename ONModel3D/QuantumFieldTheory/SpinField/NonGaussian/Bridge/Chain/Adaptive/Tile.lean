module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Prices
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Free

/-! A tiling of a block by cells of side 2^i. Every site lies in the cell of its
index, and the sites at distance at most 2^i from a site x lie in the 27 cells
around the cell of x, so a sum over them is at most 27 times the largest cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open Relative (block)
open Bridge.Prediction (observedSites mem_observedSites)
open scoped ENNReal

/-- The cell of index g, of side 2^i, in the tiling with corner o. -/
def tile (o : Site) (i : ℕ) (g : Fin 3 → ℤ) : Finset Site := block (fun k => o k + 2^i * g k) i

/-- The index of the cell which contains y. -/
def tileIndex (o : Site) (i : ℕ) (y : Site) : Fin 3 → ℤ := fun k => (y k - o k) / 2^i

/-- The indices of the cells of a block with 2^n cells on each side. -/
def tiles (n : ℕ) : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Ico 0 ((2:ℤ)^n)

/-- The indices of the 27 cells around the cell of x. -/
def nearTiles (o : Site) (i : ℕ) (x : Site) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun k => Finset.Icc (tileIndex o i x k - 1) (tileIndex o i x k + 1)

theorem mem_block_iff {o y : Site} {i : ℕ} : y ∈ block o i ↔ ∀ k, o k ≤ y k ∧ y k < o k + 2^i := by
  simp only [block,Encounter.cube,Fintype.mem_piFinset,Finset.mem_Ico]
  push_cast
  rfl

theorem mem_tile_index (o : Site) (i : ℕ) (y : Site) : y ∈ tile o i (tileIndex o i y) := by
  rw [tile,mem_block_iff]
  intro k
  have hL : (0:ℤ) < 2^i := by positivity
  have h₁ := Int.ediv_mul_le (y k - o k) hL.ne'
  have h₂ := Int.lt_ediv_add_one_mul_self (y k - o k) hL
  simp only [tileIndex]
  constructor <;> nlinarith

theorem tile_sub {o : Site} {i n : ℕ} {g : Fin 3 → ℤ} (hg : g ∈ tiles n) :
    tile o i g ⊆ block o (i+n) := by
  intro y hy
  rw [tile,mem_block_iff] at hy
  rw [mem_block_iff]
  intro k
  have hk := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hg k)
  have hL : (0:ℤ) < 2^i := by positivity
  obtain ⟨h₁,h₂⟩ := hy k
  have h₃ : (2:ℤ)^i * g k + 2^i ≤ 2^i * 2^n := by nlinarith [hk.2]
  rw [pow_add]
  constructor <;> nlinarith [hk.1]

theorem index_mem {o y : Site} {i n : ℕ} (hy : y ∈ block o (i+n)) : tileIndex o i y ∈ tiles n := by
  rw [mem_block_iff] at hy
  refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Ico.mpr ⟨?_,?_⟩
  · exact Int.ediv_nonneg (by linarith [(hy k).1]) (by positivity)
  · rw [tileIndex,Int.ediv_lt_iff_lt_mul (by positivity)]
    have := (hy k).2
    rw [pow_add] at this
    linarith

theorem nearTiles_card (o : Site) (i : ℕ) (x : Site) : (nearTiles o i x).card = 27 := by
  have h (t : ℤ) : (t + 1 + 1 - (t - 1)).toNat = 3 := by omega
  simp only [nearTiles,Fintype.card_piFinset,Int.card_Icc,h]
  norm_num

theorem index_near {o x y : Site} {i : ℕ} (h : ∀ k, |y k - x k| ≤ 2^i) :
    tileIndex o i y ∈ nearTiles o i x := by
  refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr ⟨?_,?_⟩
  · have hL : (0:ℤ) < 2^i := by positivity
    simp only [tileIndex]
    rw [Int.le_ediv_iff_mul_le hL]
    have h₁ := Int.ediv_mul_le (x k - o k) hL.ne'
    have h₂ := (abs_le.mp (h k)).1
    nlinarith
  · have hL : (0:ℤ) < 2^i := by positivity
    have h₁ := Int.lt_ediv_add_one_mul_self (x k - o k) hL
    have h₂ := (abs_le.mp (h k)).2
    have h₃ : (y k - o k) / 2^i < (x k - o k) / 2^i + 2 := by
      rw [Int.ediv_lt_iff_lt_mul hL]
      nlinarith
    simp only [tileIndex]
    omega

/-- A sum over sites near x is at most the sum over the 27 cells around x. -/
theorem near_sum {Λ : Finset Site} (F : ↥Λ → ℝ≥0∞) (o : Site) (i n : ℕ) (x : Site)
    {A : Finset ↥Λ} (hA : ∀ y ∈ A, y.val ∈ block o (i+n) ∧ ∀ k, |y.val k - x k| ≤ 2^i) :
    ∑ y ∈ A, F y ≤ ∑ g ∈ nearTiles o i x ∩ tiles n, ∑ y ∈ observedSites Λ (tile o i g), F y := by
  classical
  have h₁ : ∑ y ∈ A, F y ≤ ∑ y ∈ A, ∑ g ∈ nearTiles o i x ∩ tiles n,
      if y ∈ observedSites Λ (tile o i g) then F y else 0 := by
    refine Finset.sum_le_sum fun y hy => ?_
    obtain ⟨ha,hb⟩ := hA y hy
    have hm : tileIndex o i y.val ∈ nearTiles o i x ∩ tiles n :=
      Finset.mem_inter.mpr ⟨index_near hb,index_mem ha⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun g =>
      if y ∈ observedSites Λ (tile o i g) then F y else 0) (fun _ _ => zero_le) hm)
    rw [ite_eq_left ((mem_observedSites _ _ _).mpr (mem_tile_index o i y.val))]
  refine h₁.trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => (Finset.mem_filter.mp hy).2)
    fun _ _ _ => zero_le

/-- At most 27 cells, each at most the largest cell. -/
theorem near_sup {o : Site} {i n : ℕ} {x : Site} (c : (Fin 3 → ℤ) → ℝ≥0∞) :
    ∑ g ∈ nearTiles o i x ∩ tiles n, c g ≤ 27 * (tiles n).sup c := by
  refine (Finset.sum_le_card_nsmul _ _ ((tiles n).sup c) fun g hg =>
    Finset.le_sup (Finset.mem_inter.mp hg).2).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul' ?_ le_rfl
  have := Finset.card_le_card (Finset.inter_subset_left (s₁ := nearTiles o i x) (s₂ := tiles n))
  rw [nearTiles_card] at this
  exact_mod_cast this

/-- A power of the largest cell is at most the sum of the powers. -/
theorem sup_pow_le {S : Finset (Fin 3 → ℤ)} (c : (Fin 3 → ℤ) → ℝ≥0∞) {p : ℕ} (hp : 1 ≤ p) :
    (S.sup c)^p ≤ ∑ g ∈ S, c g ^ p := by
  rcases S.eq_empty_or_nonempty with h | h
  · subst h
    obtain ⟨p,rfl⟩ : ∃ k, p = k + 1 := ⟨p-1,by omega⟩
    simp
  · obtain ⟨g,hg,he⟩ := Finset.exists_mem_eq_sup S h c
    rw [he]
    exact Finset.single_le_sum (f := fun g => c g ^ p) (fun _ _ => zero_le) hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
