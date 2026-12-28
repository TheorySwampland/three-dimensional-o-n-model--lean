module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition

/-!
# A summable majorant on the orthant

A bound on each region where a specified coordinate is largest gives
one summable majorant, uniformly in all auxiliary parameters.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference

open Filter
open scoped Topology

variable {ι U E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [Fintype ι]

def geometric (n : ι → ℕ) : ℝ := ∏ i, ((1 : ℝ) / 2) ^ n i

theorem geometric_pos (n : ι → ℕ) : 0 < geometric n :=
  Finset.prod_pos fun _ _ => by positivity

theorem geometric_summable : Summable (geometric (ι := ι)) := by
  classical
  let q : ℝ := 1 / 2
  have hq : 0 ≤ q := by norm_num [q]
  have hs : Summable (fun n : ℕ => q ^ n) :=
    summable_geometric_of_lt_one hq (by norm_num [q])
  refine summable_of_sum_le (c := ∏ _i : ι, ∑' k : ℕ, q ^ k)
    (fun n => (geometric_pos n).le) fun s => ?_
  let t (i : ι) := s.image (fun n => n i)
  have ht : s ⊆ Fintype.piFinset t := fun n hn =>
    Fintype.mem_piFinset.mpr fun _ => Finset.mem_image_of_mem _ hn
  refine (Finset.sum_le_sum_of_subset_of_nonneg ht (fun n _ _ => (geometric_pos n).le)).trans ?_
  change ∑ n ∈ Fintype.piFinset t, ∏ i, q ^ n i ≤ _
  rw [← Finset.prod_univ_sum t (fun _ k => q ^ k)]
  refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hq _) ?_
  exact fun i _ => hs.sum_le_tsum (t i) (fun _ _ => pow_nonneg hq _)

def Leads (i : ι) (n : ι → ℕ) : Prop := ∀ j, n j ≤ n i

theorem le_geometric {i : ι} {n : ι → ℕ} (hn : Leads i n) :
    ((1 : ℝ) / 2) ^ (n i * Fintype.card ι) ≤ geometric n := by
  rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hn j)

omit [NormedSpace ℝ E] in
theorem dominated_of_leads [Nonempty ι] {f : (ι → ℕ) → U → E}
    (h : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, Leads i n → ∀ x,
      ‖f n x‖ ≤ C * ((1 : ℝ) / 2) ^ (n i * Fintype.card ι)) :
    Summation.Dominated f := by
  classical
  choose C hc hb using h
  refine ⟨fun n => (∑ i, C i) * geometric n,
    geometric_summable.mul_left _, fun n x => ?_⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image Finset.univ n Finset.univ_nonempty
  have hn : Leads i n := fun j => hm j (Finset.mem_univ j)
  exact (hb i n hn x).trans (mul_le_mul
    (Finset.single_le_sum (fun j _ => hc j) hi) (le_geometric hn) (by positivity)
    (Finset.sum_nonneg fun j _ => hc j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference
end
