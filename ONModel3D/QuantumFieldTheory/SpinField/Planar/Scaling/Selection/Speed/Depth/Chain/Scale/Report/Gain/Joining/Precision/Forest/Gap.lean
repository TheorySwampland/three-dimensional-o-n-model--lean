module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Similarity
import Mathlib.Tactic.Positivity

/-! The simultaneous gap cost of disjoint subtrees is bounded by
the cost of the original diagram. Each subtree is charged only up
to its own reading radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Set

open Network.Volume
open QFTInfra.Foundation (Point)
open scoped Classical

variable {ι κ : Type*} {σ : ι → Type*} [Fintype κ] [∀ i, Fintype (σ i)]
    {S : Finset ι} {z : κ → Point 2} {s : κ → ℝ} {D : ℝ}
    {x : ∀ i, σ i → Point 2} {r : ∀ i, σ i → ℝ} {R : ι → ℝ}

private theorem slice (h : ∀ i ∈ S, ∀ k, ∃ j, x i k = z j ∧ s j ≤ r i k)
    (hd : (S : Set ι).PairwiseDisjoint (fun i => balls (x i) (r i) (R i)))
    (u : ℝ) :
    (∑ i ∈ S, (Ioc 0 (R i)).indicator (density (x i) (r i)) u) ≤ density z s u := by
  let T := S.filter fun i => u ∈ Ioc 0 (R i)
  let F (i : ι) := balls (x i) (r i) u
  have hT : T ⊆ S := Finset.filter_subset _ _
  have hd' : (T : Set ι).PairwiseDisjoint F := by
    intro i hi j hj hij
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    exact (hd hi'.1 hj'.1 hij).mono (balls_mono _ _ hi'.2.2) (balls_mono _ _ hj'.2.2)
  have hin : (⋃ i ∈ T, F i) ⊆ balls z s u := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hp
    obtain ⟨k,hk,hp⟩ := mem_iUnion.mp hp
    obtain ⟨j,hj,hs⟩ := h i (hT hi) k
    exact mem_iUnion.mpr ⟨j,hs.trans hk,by rwa [← hj]⟩
  have hv := measureReal_mono hin (mass_finite z s u).ne
  rw [measureReal_biUnion_finset hd' (fun _ _ => measurableSet_balls _ _ _)
    (fun _ _ => (mass_finite _ _ _).ne)] at hv
  have he : (∑ i ∈ S, (Ioc 0 (R i)).indicator (density (x i) (r i)) u) =
      ∑ i ∈ T, density (x i) (r i) u := by
    unfold T
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hu : u ∈ Ioc 0 (R i)
    · rw [indicator_of_mem hu,ite_eq_left hu]
    · rw [indicator_of_notMem hu,ite_eq_right hu]
  rw [he]
  unfold density
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right hv (show 0 ≤ u^4 by positivity)

theorem omega_many (hs : ∀ j, 0 < s j) (hr : ∀ i ∈ S, ∀ k, 0 < r i k)
    (h : ∀ i ∈ S, ∀ k, ∃ j, x i k = z j ∧ s j ≤ r i k)
    (hd : (S : Set ι).PairwiseDisjoint (fun i => balls (x i) (r i) (R i)))
    (hR : ∀ i ∈ S, R i ≤ D) :
    (∑ i ∈ S, omega (x i) (r i) (R i)) ≤ omega z s D := by
  let f (i : ι) := (Ioc 0 (R i)).indicator (density (x i) (r i))
  have hf (i) (hi : i ∈ S) : Integrable (f i) volume :=
    (Network.Volume.integrable _ _ _ (hr i hi)).integrable_indicator measurableSet_Ioc
  have h₁ (i : ι) : omega (x i) (r i) (R i) = ∫ u, f i u := by
    rw [omega,← integral_indicator measurableSet_Ioc]
  have h₂ : omega z s D = ∫ u, (Ioc 0 D).indicator (density z s) u := by
    rw [omega,integral_indicator measurableSet_Ioc]
  simp_rw [h₁]
  rw [← integral_finsetSum S hf,h₂]
  refine integral_mono (integrable_finsetSum S hf)
    ((Network.Volume.integrable _ _ _ hs).integrable_indicator measurableSet_Ioc) fun u => ?_
  by_cases hu : u ∈ Ioc 0 D
  · rw [indicator_of_mem hu]
    exact slice h hd u
  rw [indicator_of_notMem hu]
  exact (Finset.sum_eq_zero (fun i hi => indicator_of_notMem
    (fun hv : u ∈ Ioc 0 (R i) => hu ⟨hv.1,hv.2.trans (hR i hi)⟩) _)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
