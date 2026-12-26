module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Match

/-! The matching polynomial in nullcone/diagram.md (7). The set of unpaired vertices
receives the weights `H`, which include the evaluation point of the polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset Selector.Circle
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum pairSum_empty)

variable {ι : Type} [LinearOrder ι] {S A : Finset ι} {u : ι} {W : ι → ι → ℝ}

theorem sum_powerset_member (S : Finset ι) (F : Finset ι → ι → ℝ) :
    (∑ T ∈ S.powerset, ∑ a ∈ T, F T a) =
      ∑ a ∈ S, ∑ T ∈ (S.erase a).powerset, F (insert a T) a := by
  have he (T : Finset ι) (a : ι) : T ∈ S.powerset ∧ a ∈ T ↔
      T ∈ S.powerset.filter (a ∈ ·) ∧ a ∈ S :=
    ⟨fun h => ⟨mem_filter.mpr h, (mem_powerset.mp h.1) h.2⟩, fun h => mem_filter.mp h.1⟩
  rw [sum_comm' (s' := fun a => S.powerset.filter (a ∈ ·)) (t' := S) he]
  refine sum_congr rfl fun a ha => ?_
  have h1 : S.powerset.filter (a ∈ ·) = ((S.erase a).powerset).image (insert a) := by
    ext T
    rw [mem_filter, mem_image, mem_powerset]
    constructor
    · rintro ⟨hT, h⟩
      exact ⟨T.erase a, mem_powerset.mpr (erase_subset_erase _ hT), insert_erase h⟩
    · rintro ⟨U, hU, rfl⟩
      exact ⟨insert_subset ha ((mem_powerset.mp hU).trans (erase_subset _ _)), mem_insert_self _ _⟩
  rw [h1, sum_image]
  intro T hT U hU ht
  have hT' : a ∉ T := fun hm => notMem_erase _ _ (mem_powerset.mp hT hm)
  have hU' : a ∉ U := fun hm => notMem_erase _ _ (mem_powerset.mp hU hm)
  rw [← erase_insert hT', ht, erase_insert hU']

/-- The signed perfect matching sum. -/
def paired (W : ι → ι → ℝ) (S : Finset ι) : ℝ := pairSum (fun x y => -W x y) S

@[simp] theorem paired_empty (W : ι → ι → ℝ) : paired W ∅ = 1 := pairSum_empty _

theorem paired_insert (hW : ∀ a b, W a b = W b a) (hu : u ∉ S) :
    paired W (insert u S) = -(∑ a ∈ S, W u a * paired W (S.erase a)) := by
  simp only [paired]
  rw [pairSum_expand (fun a b => congrArg Neg.neg (hW a b)) _ (mem_insert_self _ _),
    erase_insert hu]
  simp only [neg_mul, sum_neg_distrib]

/-- Matching polynomial with monomer weights `H`. -/
def matching (W : ι → ι → ℝ) (H : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ T ∈ S.powerset, paired W T * ∏ v ∈ S \ T, H v

@[simp] theorem matching_empty (W : ι → ι → ℝ) (H : ι → ℝ) : matching W H ∅ = 1 := by
  simp [matching]

theorem matching_insert (hW : ∀ a b, W a b = W b a) (H : ι → ℝ) (hu : u ∉ S) :
    matching W H (insert u S) = H u * matching W H S -
      ∑ a ∈ S, W u a * matching W H (S.erase a) := by
  rw [matching, sum_powerset_insert hu, sub_eq_add_neg]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [matching, mul_sum]
    refine sum_congr rfl fun T hT => ?_
    have ht : u ∉ T := fun h => hu ((mem_powerset.mp hT) h)
    rw [insert_sdiff_of_notMem _ ht, prod_insert (fun h => hu (mem_sdiff.mp h).1)]
    ring
  · let F (T : Finset ι) (a : ι) :=
      W u a * paired W (T.erase a) * ∏ v ∈ S \ T, H v
    have he (T) (hT : T ∈ S.powerset) :
        paired W (insert u T) * (∏ v ∈ insert u S \ insert u T, H v) = -(∑ a ∈ T, F T a) := by
      rw [paired_insert hW (fun h => hu (mem_powerset.mp hT h)), insert_sdiff_insert,
        sdiff_insert_of_notMem hu, neg_mul, sum_mul]
    rw [sum_congr rfl he, sum_neg_distrib, sum_powerset_member]
    refine congrArg Neg.neg (sum_congr rfl fun a _ => ?_)
    rw [matching, mul_sum]
    refine sum_congr rfl fun T hT => ?_
    have ha : a ∉ T := fun h => notMem_erase _ _ (mem_powerset.mp hT h)
    have hs : S \ insert a T = S.erase a \ T := by ext; simp; tauto
    unfold F
    rw [erase_insert ha, hs, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
