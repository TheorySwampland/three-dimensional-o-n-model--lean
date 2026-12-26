module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact.Definition

/-! Move a pair of overlapping slots to the front, retaining their
multiplicity even when the two windows are identical. The permutations
act separately on the two signs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact

open Critical (RealTest)

variable {P N : List RealTest}

private theorem same_sign (hp : ¬ P.Pairwise Apart) :
    ∃ f g Q, P.Perm (f :: g :: Q) ∧ ¬ Apart f g := by
  by_contra hn
  refine hp (List.pairwise_of_forall_sublist fun {f g} hfg => ?_)
  obtain ⟨Q,hQ⟩ := hfg.exists_perm_append
  exact Classical.byContradiction fun h => hn ⟨f,g,Q,hQ,h⟩

theorem pair (he : ¬ (P ++ N).Pairwise Apart) :
    (∃ f g Q, P.Perm (f :: g :: Q) ∧ ¬ Apart f g) ∨
    (∃ f g Q, N.Perm (f :: g :: Q) ∧ ¬ Apart f g) ∨
    (∃ f g Q R, P.Perm (f :: Q) ∧ N.Perm (g :: R) ∧ ¬ Apart f g) := by
  by_cases hp : P.Pairwise Apart
  · by_cases hn : N.Pairwise Apart
    · refine Or.inr (Or.inr ?_)
      by_contra hc
      refine he (List.pairwise_append.mpr ⟨hp, hn, fun f hf g hg => ?_⟩)
      obtain ⟨Q,hQ⟩ := (List.singleton_sublist.mpr hf).exists_perm_append
      obtain ⟨R,hR⟩ := (List.singleton_sublist.mpr hg).exists_perm_append
      exact Classical.byContradiction fun h => hc ⟨f,g,Q,R,hQ,hR,h⟩
    exact Or.inr (Or.inl (same_sign hn))
  exact Or.inl (same_sign hp)

theorem cross (f g : RealTest) (P N : List RealTest) :
    ((f :: P) ++ (g :: N)).Perm (f :: g :: (P ++ N)) :=
  List.perm_middle.cons f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact
