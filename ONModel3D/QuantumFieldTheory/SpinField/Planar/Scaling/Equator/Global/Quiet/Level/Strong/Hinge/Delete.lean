module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Tip

/-! For the two opposite changes of the condition remove only the
excess outside the final cap. The entire overlap stays in the
condition, even within the small deleted balls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Set
open Strong.Opening
open Refined.Cell (Seam)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H} {G : Ground H} {D P F Y A B U X R : Set ℂ}

local notation "𝓜" => planeNet G.net

def retained (D P A B : Set ℂ) := D ∩ (P ∪ exterior A ∩ exterior B)

def chip (D P A : Set ℂ) := (D ∩ A) \ closure P

theorem retained_symm : retained D P A B = retained D P B A := by
  rw [retained,retained,inter_comm (exterior A)]

theorem retained_open (hd : IsOpen D) (hp : IsOpen P) :
    IsOpen (retained D P A B) :=
  hd.inter (hp.union ((exterior_open _).inter (exterior_open _)))

theorem chip_open (hd : IsOpen D) (ha : IsOpen A) : IsOpen (chip D P A) :=
  (hd.inter ha).sdiff isClosed_closure

theorem retained_apart : Disjoint (retained D P A B) (chip D P A) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨_,h|h⟩ ⟨⟨_,ha⟩,hp⟩
  · exact hp (subset_closure h)
  exact h.1 (subset_closure ha)

theorem deleted_cover (m : Seamless 𝓜) (hd : IsOpen D) (hp : IsOpen P)
    (ha : IsOpen A) (hb : IsOpen B) (hr : Seam 𝓜 (frontier P))
    (hs : Seam 𝓜 (frontier A)) (ht : Seam 𝓜 (frontier B)) :
    𝓜 D ≤ join (join (𝓜 (retained D P A B)) (𝓜 (chip D P A))) (𝓜 (chip D P B)) := by
  rw [← union_net m (retained_open hd hp) (chip_open hd ha),
    ← union_net m ((retained_open hd hp).union (chip_open hd ha)) (chip_open hd hb)]
  refine (((hr.union hs).union ht).unbounded m hd).le.trans (m.planar.isotone ?_)
  intro z hz
  by_cases hP : z ∈ closure P
  · have hi : z ∈ P := interior_subset (by_contra fun h => hz.2 (.inl (.inl ⟨hP,h⟩)))
    exact .inl (.inl ⟨hz.1,.inl hi⟩)
  by_cases hA : z ∈ closure A
  · have hi : z ∈ A := interior_subset (by_contra fun h => hz.2 (.inl (.inr ⟨hA,h⟩)))
    exact .inl (.inr ⟨⟨hz.1,hi⟩,hP⟩)
  by_cases hB : z ∈ closure B
  · have hi : z ∈ B := interior_subset (by_contra fun h => hz.2 (.inr ⟨hB,h⟩))
    exact .inr ⟨⟨hz.1,hi⟩,hP⟩
  exact .inl (.inl ⟨hz.1,.inr ⟨hA,hB⟩⟩)

/-- A tip with its own surrounding frame, separated from all
parts of the remote computation. -/
structure Isolated (M : Set ℂ → VonNeumannAlgebra H) (D F A B X Y : Set ℂ)
    : Prop extends Tip M D F A where
  full : A ⊆ F
  away : B ⊆ exterior F
  outside : X ⊆ exterior F
  far : Y ⊆ exterior F

namespace Isolated

variable (p : Isolated (planeNet G.net) D F A B X Y)
include p

theorem preserved :
    (D ∩ F) \ closure A ⊆ retained D P A B ∩ F := by
  rintro z ⟨⟨hd,hf⟩,ha⟩
  have h : z ∈ exterior B := by
    have hi : closure B ⊆ Fᶜ := closure_minimal
      (p.away.trans (compl_subset_compl.mpr subset_closure)) p.frame.isClosed_compl
    exact fun hb => hi hb hf
  exact ⟨⟨hd,.inr ⟨ha,h⟩⟩,hf⟩

theorem local_le (m : Seamless 𝓜) (hp : IsOpen P) :
    join (join (𝓜 (retained D P A B)) (𝓜 X)) (𝓜 Y) ≤
      join (𝓜 (retained D P A B ∩ F)) (𝓜 (exterior F)) :=
  join_le.mpr ⟨join_le.mpr ⟨divide_out m (retained_open p.side hp) p.frame p.rim,
    (m.planar.isotone p.outside).trans (le_join_right _ _)⟩,
    (m.planar.isotone p.far).trans (le_join_right _ _)⟩

theorem separate (m : Seamless 𝓜) :
    Apart (join (𝓜 (retained D P A B ∩ F)) (𝓜 (exterior F))) (𝓜 (chip D P A)) :=
  (m.planar.locality (retained_apart.mono_left inter_subset_left)).join_left
    (m.planar.locality ((outside_disjoint F).mono_right
      ((sdiff_subset.trans inter_subset_right).trans p.full)))

theorem cost [TopologicalSpace.SeparableSpace H] (m : Seamless 𝓜) (v : Vacuum x)
    (g : Vacuum G.vacuum)
    (hc : ∀ W, IsOpen W → Set.Nonempty W → Cyclic (𝓜 W) G.vacuum) :
    chargeAt x (𝓜 (retained D P A B ∩ F))
      (join (𝓜 (retained D P A B ∩ F)) (𝓜 (exterior F))) (𝓜 (chip D P A)) ≤
      frameCharge x 𝓜 (exterior D) F (D ∩ F ∩ A) := by
  exact p.toTip.charge m v g hc p.preserved
    (inter_subset_inter_left _ inter_subset_left) (chip_open p.side p.hole)
    (sdiff_subset.trans (inter_subset_inter_right _ p.full))
    (retained_apart.mono_left inter_subset_left)

end Isolated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
end
