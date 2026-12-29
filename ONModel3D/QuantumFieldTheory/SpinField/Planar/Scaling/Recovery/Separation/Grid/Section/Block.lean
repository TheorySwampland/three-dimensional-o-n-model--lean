module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Definition
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum

/-! Inside any bounded physical ball a closed partition of the
complement admits a compact separator. Use the middle level of a
continuous function distinguishing the two closed pieces. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Grid.Section

open QFTInfra.Foundation Metric

theorem blocks {U V W F G : Set (Point 2)}
    (hF : IsClosed F) (hG : IsClosed G) (hd : Disjoint F G)
    (he : Wᶜ = F ∪ G) (hu : U ⊆ F) (hv : V ⊆ G) (R : ℝ) :
    ∃ K : Set (Point 2), IsCompact K ∧ K ⊆ W ∧
      ∀ x ∈ U, ∀ y ∈ V, ¬JoinedIn (closedBall 0 R \ K) x y := by
  obtain ⟨f,hf,hg,_⟩ := exists_continuous_zero_one_of_isClosed hF hG hd
  let K := closedBall (0 : Point 2) R ∩ f ⁻¹' {(1/2 : ℝ)}
  refine ⟨K,(isCompact_closedBall _ _).inter_right
    (isClosed_singleton.preimage f.continuous),?_,?_⟩
  · intro z hz
    have hz' : f z = 1/2 := hz.2
    by_contra hn
    have hh : z ∈ Wᶜ := hn
    rw [he] at hh
    rcases hh with h|h
    · rw [show f z = 0 from hf h] at hz'
      norm_num at hz'
    rw [show f z = 1 from hg h] at hz'
    norm_num at hz'
  rintro x hx y hy ⟨γ,hγ⟩
  have h₁ : f x = 0 := hf (hu hx)
  have h₂ : f y = 1 := hg (hv hy)
  obtain ⟨t,ht⟩ := intermediate_value_univ 0 1 (f.continuous.comp γ.continuous)
    (show (1/2 : ℝ) ∈ Set.Icc _ _ from by norm_num [h₁,h₂])
  exact (hγ t).2 ⟨(hγ t).1,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Grid.Section
