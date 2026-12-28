module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Animal.Search
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Animal.Sparse

/-! One deterministic family covers all greedy selections simultaneously.
A further power of two per site controls their exponential moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Animal

open Critical NonGaussian MeasureTheory Filter

open scoped Classical
def choices (o : Site) (n : ℕ) : Finset (Finset Site) :=
  ((animals o n).biUnion Finset.powerset).filter Separate

theorem card_choices (o : Site) (n : ℕ) :
    (choices o n).card ≤ 2^(degree*(n+1)) * 2^(n+1) := by
  refine (Finset.card_filter_le _ _).trans ?_
  refine (Finset.card_biUnion_le_card_mul (animals o n) Finset.powerset (2^(n+1)) ?_).trans
    (Nat.mul_le_mul_right _ (animals_card o n))
  intro S hs
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) (member_size hs)

theorem chosen {o : Site} {n : ℕ} {T : Finset Site} (ht : T ∈ choices o n) :
    Separate T ∧ T.card ≤ n+1 := by
  obtain ⟨hh,hs⟩ := Finset.mem_filter.mp ht
  obtain ⟨S,hS,hT⟩ := Finset.mem_biUnion.mp hh
  exact ⟨hs,(Finset.card_le_card (Finset.mem_powerset.mp hT)).trans (member_size hS)⟩

theorem selection {o : Site} {n : ℕ} {S : Finset Site} (hs : Rooted o S)
    (hn : S.card ≤ n) (f : Site → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∃ T ∈ choices o n, ∑ i ∈ S, f i ≤ multiplicity * ∑ i ∈ T, f i := by
  obtain ⟨T,hT,ha,hb⟩ := sparse f hf (insert o S)
  exact ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
    ⟨_,hs.member hn,Finset.mem_powerset.mpr hT⟩,ha⟩,
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _)
      (fun i _ _ => hf i)).trans hb⟩

def entropy : ℝ := (degree : ℝ) + 2

theorem entropy_pos : 0 < entropy := by unfold entropy; positivity

theorem entropy_bound (o : Site) (n : ℕ) :
    ((choices o n).card : ℝ) * 2^(n+1) ≤ Real.exp (entropy * (n+1)) := by
  have hc := Nat.cast_le (α := ℝ) |>.mpr (card_choices o n)
  push_cast at hc
  have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 2^(n+1))).trans ?_
  calc
    _ ≤ (Real.exp 1)^(degree*(n+1)) * Real.exp 1 ^ (n+1) * Real.exp 1 ^ (n+1) := by gcongr
    _ = _ := by
      rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_add]
      push_cast
      unfold entropy
      congr 1
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Animal
end
