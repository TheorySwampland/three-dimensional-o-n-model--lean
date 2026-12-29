module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Split.Boundary
public import UniqueCFT.Entropy.Isolated.Extension
public import UniqueCFT.Conformal.Notch.Reserve
public import UniqueCFT.Entropy.TypeI.Annulus
import Mathlib.Topology.Connected.Clopen

/-! Two separated factorial windows with a common cyclic vector. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting

open Set UniqueCFT.Geometry.Wedge UniqueCFT.Entropy UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion
open Contact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H} {Ω : H}

private theorem squareUnion_factor (hl : PlanarLocal (planeNet N))
    (hr : PlanarRigid Ω (planeNet N)) (hh : HorizontalRemoval N)
    (hi : ∀ a ∈ (planeNet N univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (S : Finset ℂ) (r : ℝ)
    (a : H →L[ℂ] H) (ha : a ∈ planeNet N (squareUnion S r))
    (hc : a ∈ (planeNet N (squareUnion S r)).commutant) :
    ∃ c : ℂ, a = c • (1 : H →L[ℂ] H) := by
  apply hi a (anti (squareUnion_generation hr hh S r) ?_)
  rw [commutant_join]
  have hd : Disjoint (squareUnion S r) (closure (squareUnion S r))ᶜ :=
    disjoint_left.mpr fun _ hp he => he (subset_closure hp)
  exact ⟨hc,hl.locality hd ha⟩

theorem empty_scalar (hl : PlanarLocal (planeNet N))
    (hi : ∀ a ∈ (planeNet N univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    {a : H →L[ℂ] H} (ha : a ∈ planeNet N ∅) :
    ∃ c : ℂ, a = c • (1 : H →L[ℂ] H) :=
  hi a (hl.locality (show Disjoint (∅ : Set ℂ) univ from by simp) ha)

/-- Two strictly nested finite square unions give factorial algebras on
either side. The visible gap supplies a cyclic vector for their joint commutant. -/
theorem windows {G : Ground H} (hl : PlanarLocal (planeNet G.net))
    (hr : PlanarRigid G.vacuum (planeNet G.net)) (hh : HorizontalRemoval G.net)
    (hi : ∀ a ∈ (planeNet G.net univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (he : Isolated.ExteriorFinite G.vacuum (planeNet G.net))
    {U V : Set ℂ} (hUV : TypeI.Inside U V) (ho : IsOpen V) (hV : V.Nonempty) :
    ∃ A B : VonNeumannAlgebra H,
      planeNet G.net U ≤ A ∧ (planeNet G.net V).commutant ≤ B ∧ Apart A B ∧
      FiniteInfo G.vacuum A B ∧ Cyclic A G.vacuum ∧ Cyclic B G.vacuum ∧
      Cyclic (join A B).commutant G.vacuum ∧
      (∀ a ∈ A, a ∈ A.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H)) ∧
      (∀ b ∈ B, b ∈ B.commutant → ∃ c : ℂ, b = c • (1 : H →L[ℂ] H)) := by
  obtain ⟨z,hz⟩ := hV
  obtain ⟨S,r,_,hP,hPQ,hQV⟩ := rectangular_collar (hUV.compact.insert z) ho
    (insert_subset hz hUV.sub)
  let P := squareUnion S r
  let Q := squareUnion S (2*r)
  have h₁ : P ⊆ Q := subset_closure.trans hPQ
  have h₂ : Q ⊆ V := subset_closure.trans hQV
  have hp : P.Nonempty := ⟨z,hP (mem_insert _ _)⟩
  have hq : Q.Nonempty := hp.mono h₁
  have hpo : IsOpen P := squareUnion_open S r
  have hqo : IsOpen Q := squareUnion_open S (2*r)
  have hpb : Bornology.IsBounded P := (squareUnion_window S r).bounded
  have hqb : Bornology.IsBounded Q := (squareUnion_window S (2*r)).bounded
  refine ⟨planeNet G.net P,(planeNet G.net Q).commutant,
    hl.isotone (subset_closure.trans ((subset_insert _ _).trans hP)),anti (hl.isotone h₂),
    ?_,he P Q hpo hpb hqo hq hPQ,Notch.plane_cyclic G P hpo hp,?_,?_,?_,?_⟩
  · change planeNet G.net P ≤ (planeNet G.net Q).commutant.commutant
    rw [VonNeumannAlgebra.commutant_commutant]
    exact hl.isotone h₁
  · have hdis : Disjoint (closure Q)ᶜ Q :=
      disjoint_left.mpr fun _ hz hq' => hz (subset_closure hq')
    exact (Notch.plane_cyclic G _ isClosed_closure.isOpen_compl
      (nonempty_compl.mpr hqb.isCompact_closure.ne_univ)).mono (hl.locality hdis)
  · let W := Q \ closure P
    have hW : W.Nonempty := by
      by_contra hn
      have hE : closure P = Q := hPQ.antisymm fun w hw =>
        by_contra fun h => hn ⟨w,hw,h⟩
      have hC : IsClopen (closure P) := ⟨isClosed_closure,hE.symm ▸ hqo⟩
      exact hpb.isCompact_closure.ne_univ (hC.eq_univ (hE.symm ▸ hq))
    have hl' : Apart (planeNet G.net W) (planeNet G.net P) :=
      hl.locality (disjoint_left.mpr fun _ hw hp' => hw.2 (subset_closure hp'))
    have hr' : Apart (planeNet G.net W) (planeNet G.net Q).commutant := by
      change planeNet G.net W ≤ (planeNet G.net Q).commutant.commutant
      rw [VonNeumannAlgebra.commutant_commutant]
      exact hl.isotone sdiff_subset
    exact (Notch.plane_cyclic G W (hqo.sdiff isClosed_closure) hW).mono (hl'.join_right hr')
  · exact squareUnion_factor hl hr hh hi S r
  · intro b hb hc
    rw [VonNeumannAlgebra.commutant_commutant] at hc
    exact squareUnion_factor hl hr hh hi S (2*r) b hc hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting
end
