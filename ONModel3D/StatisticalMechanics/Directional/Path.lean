module

public import ONModel3D.StatisticalMechanics.Directional.Neighbor

/-! Self-avoiding paths counted with a fixed terminal vertex. The next
step deletes the current site. See ising-ii/random.md, lines 95–110. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

variable {U B S : Finset Site} {x y i j : Site} {n : ℕ} {K : Site → Site → ℝ}

def around (U : Finset Site) (i : Site) := U ∩ adjacent i

theorem mem_around : j ∈ around U i ↔ j ∈ U ∧ j ∈ adjacent i := Finset.mem_inter

theorem card_around (U : Finset Site) (i : Site) : (around U i).card ≤ 6 :=
  (Finset.card_le_card Finset.inter_subset_right).trans (card_adjacent i)

theorem mem_erase_of_around (h : j ∈ around U i) : j ∈ U.erase i := by
  obtain ⟨hu,he⟩ := mem_around.mp h
  exact Finset.mem_erase.mpr ⟨fun h => not_adjacent i (h ▸ he),hu⟩

theorem around_erase (U : Finset Site) (i x : Site) :
    around (U.erase x) i = (around U i).erase x := by
  ext j
  simp only [mem_around,Finset.mem_erase,and_assoc]

theorem around_swap (U : Finset Site) (f : Site → Site → ℝ) :
    (∑ i ∈ U, ∑ j ∈ around U i, f i j) = ∑ j ∈ U, ∑ i ∈ around U j, f i j := by
  have he (k : Site) : around U k = U.filter (· ∈ adjacent k) := by
    ext l
    exact mem_around.trans Finset.mem_filter.symm
  simp only [he,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : j ∈ adjacent i
  · rw [ite_eq_left h,ite_eq_left (adjacent_symm h)]
  · rw [ite_eq_right h,ite_eq_right (mt adjacent_symm h)]

def path (K : Site → Site → ℝ) (y : Site) : ℕ → Finset Site → Site → ℝ
  | 0, U, i => if i = y ∧ i ∈ U then 1 else 0
  | n+1, U, i => if i ∈ U then
      ∑ j ∈ around U i, K i j * path K y n (U.erase i) j else 0

theorem path_step (hi : i ∈ U) :
    path K y (n+1) U i = ∑ j ∈ around U i, K i j * path K y n (U.erase i) j := by
  rw [path,ite_eq_left hi]

theorem path_nonneg (hk : ∀ i j, 0 ≤ K i j) (y : Site) (n : ℕ) (U : Finset Site) (i : Site) :
    0 ≤ path K y n U i := by
  induction n generalizing U i with
  | zero => rw [path]; split <;> simp
  | succ n ih =>
    rw [path]
    split
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (hk i j) (ih _ _)
    · exact le_rfl

theorem path_mono (hk : ∀ i j, 0 ≤ K i j) (y : Site) (n : ℕ)
    (hu : U ⊆ B) (i : Site) : path K y n U i ≤ path K y n B i := by
  induction n generalizing U B i with
  | zero =>
    rw [path,path]
    split
    · rename_i h
      rw [ite_eq_left ⟨h.1, hu h.2⟩]
    · split <;> simp
  | succ n ih =>
    by_cases hi : i ∈ U
    · rw [path_step hi,path_step (hu hi)]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        (show around U i ⊆ around B i from Finset.inter_subset_inter hu (Finset.Subset.refl _))
        (fun j _ _ => mul_nonneg (hk i j) (path_nonneg hk _ _ _ _)))
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (ih (Finset.erase_subset_erase i hu) j) (hk i j)
    · rw [path,ite_eq_right hi]
      exact path_nonneg hk _ _ _ _

def count := path (fun _ _ => 1)

theorem count_nonneg (y : Site) (n : ℕ) (U : Finset Site) (i : Site) :
    0 ≤ count y n U i := path_nonneg (fun _ _ => zero_le_one) y n U i

theorem count_step (hi : i ∈ U) :
    count y (n+1) U i = ∑ j ∈ around U i, count y n (U.erase i) j := by
  simp only [count,path_step hi,one_mul]

theorem count_mono (y : Site) (n : ℕ) (hu : U ⊆ B) (i : Site) :
    count y n U i ≤ count y n B i := path_mono (fun _ _ => zero_le_one) y n hu i

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
