module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Phase

/-! The signed low-order terms including the auxiliary labels, with the lattice limit
taken at fixed auxiliary count and fixed distinct positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Filter MeasureTheory Finset Selector.Circle
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum pairSum_empty)
open Tensor (corner)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {f : Fin n → Fin N → ℝ} {p : Fin n → Space} {s A D : Finset (Fin n)}

/-- The term with optional double labels at `D`, before the factor `(-1) ^ D.card`. -/
def term (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (A s : Finset (Fin n)) (t : ℝ)
    (D : Finset (Fin n)) : ℝ :=
  transform t A s D (word i j ν R f x)

theorem term_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hL : Low i j ν)
    (hα : Chain.Positive i j ν) (hf : ∀ l, ∑ a ∈ univ.erase i, f l a ^ 2 = 1)
    (hp : Apart p) (hs : Disjoint s A) (hD : D ⊆ s) (hd : D.card ≤ 2) (t : ℝ) :
    Tendsto (fun R => term i j ν R f (fun l => corner R (p l)) A s t D -
      ((Chain.coefficient i j ν R / 2) ^ D.card * partialSum (edge i f p) t A s D +
        correction i j ν R f p D * partialSum (edge i f p) t A (s \ D) ∅)) atTop (𝓝 0) := by
  have he (R) : correction i j ν R f p D = 0 ∨ D.card = 2 := by
    rcases hd.lt_or_eq with hlt | h2
    · exact .inl (correction_zero h hij R p (fun l _ => hf l) (by omega))
    · exact .inr h2
  have heq (R : ℕ) := transform_contraction (W := edge i f p) edge_comm hs hD (he R)
    (Chain.coefficient i j ν R) t
  simp only [term, ← heq, transform, ← sum_sub_distrib, ← mul_sub]
  rw [← sum_const_zero (s := A.powerset)]
  refine tendsto_finsetSum _ fun T _ => ?_
  simpa only [mul_zero] using (low_terms h hij hL hα hf hp
    (hD.trans (subset_union_left (s₂ := T))) hd).const_mul
      ((-t) ^ T.card * phase (s.card + D.card + T.card))

theorem wick_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hL : Low i j ν)
    (hP : Chain.Pinch i j ν) (hα : Chain.Positive i j ν)
    (hf : ∀ l, ∑ a ∈ univ.erase i, f l a ^ 2 = 1)
    (hp : Apart p) (hs : Disjoint s A) (hW : ∀ k ∈ s, ∀ l ∈ s, edge i f p k l ≤ 1)
    {B K : ℝ} (hB : ∀ᶠ R in atTop, ‖Chain.coefficient i j ν R‖ ≤ B)
    (hk : B ^ 2 + 1 ≤ K / 4) (t : ℝ) :
    ∀ᶠ R in atTop, Wick (edge i f p) s A K (Chain.coefficient i j ν R / 2) t
      (term i j ν R f (fun l => corner R (p l)) A s t) := by
  have htol := tolerance_pos s.card K
  have h1 : ∀ᶠ R in atTop, ∀ D ∈ s.powerset, D.card ≤ 2 →
      |term i j ν R f (fun l => corner R (p l)) A s t D -
        ((Chain.coefficient i j ν R / 2) ^ D.card * partialSum (edge i f p) t A s D +
          correction i j ν R f p D * partialSum (edge i f p) t A (s \ D) ∅)| ≤
        tolerance s.card K := by
    refine (Finset.eventually_all _).mpr fun D hD => ?_
    by_cases hd : D.card ≤ 2
    · have ht := term_limit h hij hL hα hf hp hs (mem_powerset.mp hD) hd t
      exact (ht.abs.eventually_le_const (by rwa [abs_zero] : |(0 : ℝ)| < tolerance s.card K)).mono
        fun _ hR _ => hR
    · exact .of_forall fun _ h' => (hd h').elim
  have h2 : ∀ᶠ R in atTop, ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      |correction i j ν R f p {u, v}| ≤ K / 4 := by
    refine (Finset.eventually_all _).mpr fun u hu =>
      (Finset.eventually_all _).mpr fun v hv => ?_
    by_cases hne : u ≠ v
    · exact (correction_le h hij hP hf hp hB hne (hW u hu v hv)).mono fun _ hR _ => hR.trans hk
    · exact .of_forall fun _ h' => (hne h').elim
  filter_upwards [h1, h2] with R hR hc
  refine ⟨?_, fun u hu => ?_, fun u hu v hv huv => ?_⟩
  · have h3 := correction_zero (D := ∅) h hij R p (fun l _ => hf l) (by simp)
    simpa only [h3, card_empty, pow_zero, one_mul, zero_mul, add_zero] using
      hR ∅ (mem_powerset.mpr (empty_subset _)) (by simp)
  · have h3 := correction_zero (D := {u}) h hij R p (fun l _ => hf l) (by simp)
    simpa only [h3, card_singleton, pow_one, zero_mul, add_zero] using
      hR {u} (mem_powerset.mpr (singleton_subset_iff.mpr hu)) (by simp)
  · refine ⟨_, hc u hu v hv huv, ?_⟩
    simpa only [card_pair huv] using hR {u, v} (mem_powerset.mpr
      (insert_subset hu (singleton_subset_iff.mpr hv))) card_le_two

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
