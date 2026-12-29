module

public import UniqueCFT.Entropy.TypeI.Annulus
public import UniqueCFT.Entropy.Pulse.NotchSeam
public import UniqueCFT.Entropy.Notch.Seam
import Mathlib.Topology.Connected.Clopen

/-! Positive-collar duality gives thick duality on the same plane. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale

open Set Metric UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H}

private theorem exterior_cover (hm : PlanarLocal (planeNet N)) (hh : HorizontalRemoval N)
    {U V : Set ℂ} (hu : IsOpen U) :
    planeNet N (closure (closure V \ U))ᶜ ≤ join (planeNet N U) (planeNet N V).commutant := by
  refine (hh.join (t := 0) (C := (closure V)ᶜ) isClosed_closure.isOpen_compl hu isClosed_closure.isOpen_compl ?_).trans
    (join_mono le_rfl (hm.locality ?_))
  · intro z hz _
    by_cases hU : z ∈ U
    · exact Or.inl hU
    exact Or.inr fun hV => hz (subset_closure ⟨hV,hU⟩)
  exact Set.disjoint_left.mpr fun _ hz hv => hz (subset_closure hv)

private theorem collar_dual (hm : PlanarLocal (planeNet N)) (hh : HorizontalRemoval N)
    (ho : UniqueCFT.Entropy.Notch.Outer (planeNet N)) {U V A : Set ℂ}
    (hu : IsOpen U) (ha : IsOpen A) (hne : A.Nonempty)
    (hc : IsCompact (closure V \ U)) (hs : closure V \ U ⊆ A) :
    (planeNet N A).commutant ≤ join (planeNet N U) (planeNet N V).commutant := by
  have ht := ho hc.isBounded ha hne (by rwa [hc.isClosed.closure_eq])
  have hd := anti ht
  rw [VonNeumannAlgebra.commutant_commutant] at hd
  exact hd.trans (exterior_cover hm hh hu)

/-- The collar may be disconnected, and the enclosing open set need
not be bounded. Only the collar itself must fit inside it. -/
theorem thick_of_outer (hm : PlanarLocal (planeNet N)) (hh : HorizontalRemoval N)
    (ho : UniqueCFT.Entropy.Notch.Outer (planeNet N)) :
    UniqueCFT.Entropy.TypeI.ThickDual (planeNet N) := by
  intro A K U W V hA hK hU hW hV
  rcases A.eq_empty_or_nonempty with he | ha
  · have hsub : V ⊆ A \ closure K := hV.subset.trans (by rw [he]; exact empty_subset _)
    exact (anti (hm.isotone hsub)).trans (le_join_right _ _)
  have hki : closure K ⊆ A := hK.sub.trans (hU.subset.trans (hW.subset.trans hV.subset))
  have hne : (A \ closure K).Nonempty := by
    by_contra hn
    have he : closure K = A := Subset.antisymm hki fun z hz =>
      by_contra fun h => hn ⟨z,hz,h⟩
    have hc : IsClopen (closure K) := ⟨isClosed_closure,he.symm ▸ hA⟩
    exact hK.compact.ne_univ (hc.eq_univ (he.symm ▸ ha))
  apply collar_dual hm hh ho hU.isOpen (hA.sdiff isClosed_closure) hne
  · exact hV.compact.diff hU.isOpen
  exact fun _ h => ⟨hV.sub h.1,fun hk' => h.2 (hK.sub hk')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale
end
