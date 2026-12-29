module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Balance
public import UniqueCFT.Entropy.WordConditional

/-! Conditional information of two overlapping windows in an arbitrary
vector state of the net. Symmetry and the chain rule follow from the
algebras of the windows, so no transfer from a lattice is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Set Metric
open Physical (Facing amount)
open UniqueCFT.Entropy.Sweep (CircleCover PlanarLocal)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {M : Set ℂ → VonNeumannAlgebra H} {A B E F G : Set ℂ}

/-- What two windows know about each other beyond their common part. -/
def info (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (F G : Set ℂ) : ℝ≥0∞ :=
  amount ξ M (F ∩ G) F G

/-- Open bounded windows whose boundaries enter each other through circles. -/
structure Crossed (F G : Set ℂ) : Prop where
  first : IsOpen F
  first_bounded : Bornology.IsBounded F
  last : IsOpen G
  last_bounded : Bornology.IsBounded G
  forth : Facing F G
  back : Facing G F

theorem Crossed.symm (h : Crossed F G) : Crossed G F :=
  ⟨h.last,h.last_bounded,h.first,h.first_bounded,h.back,h.forth⟩

/-- A net that is local and does not see circles. -/
structure Seamless (M : Set ℂ → VonNeumannAlgebra H) : Prop where
  planar : PlanarLocal M
  cover : ∀ r : ℝ, 0 < r → CircleCover M r

theorem Crossed.glue (h : Crossed F G) (hM : Seamless M) :
    M F = join (M (F ∩ G)) (M (F \ closure G)) := by
  have hg := h.forth.glue hM.planar.isotone hM.cover h.first h.first_bounded h.last
    isOpen_univ (subset_univ _)
  rwa [inter_univ, inter_univ] at hg

theorem Seamless.union_le (hM : Seamless M) (ha : IsOpen A) (hb : IsOpen B)
    (ha' : Bornology.IsBounded A) (hb' : Bornology.IsBounded B) :
    M (A ∪ B) ≤ join (M A) (M B) := by
  apply hM.cover 1 one_pos _ (ha.union hb) (ha'.union hb') 0
  rintro z ⟨hz | hz,_⟩
  · obtain ⟨d,hd,he⟩ := Metric.isOpen_iff.mp ha z hz
    exact ⟨d,hd,he.trans subset_union_left,(hM.planar.isotone he).trans (le_join_left ..)⟩
  · obtain ⟨d,hd,he⟩ := Metric.isOpen_iff.mp hb z hz
    exact ⟨d,hd,he.trans subset_union_right,(hM.planar.isotone he).trans (le_join_right ..)⟩

private theorem outer_matrix (hM : Seamless M) (ha : IsOpen A) (hb : Bornology.IsBounded A)
    (B : Set ℂ) : Approximable (M (A \ closure B)) :=
  hM.planar.matrix _ (ha.sdiff isClosed_closure) (hb.subset sdiff_subset)

private theorem apart_outer (hM : Seamless M) (h : A ⊆ B) (E : Set ℂ) :
    Apart (M A) (M (E \ closure B)) :=
  hM.planar.locality (disjoint_left.mpr fun _ hz hw => hw.2 (subset_closure (h hz)))

private theorem swap (v : Vacuum ξ) {L D R : VonNeumannAlgebra H} (hl : Approximable L)
    (hr : Approximable R) (h₁ : Apart L D) (h₂ : Apart L R) (h₃ : Apart D R) :
    chargeAt ξ D (join D L) R = chargeAt ξ D (join D R) L :=
  FiniteChain.symmetric v.finite v.unit (adjoins ξ) hl hr h₁ h₂ h₃

/-- The information as the cost of growing the common part to the first window. -/
theorem info_left (hM : Seamless M) (h : Crossed F G) :
    info ξ M F G = chargeAt ξ (M (F ∩ G)) (M F) (M (G \ closure F)) := by
  rw [info, amount, UniqueCFT.Entropy.Sweep.Curve.charge, ← h.glue hM]

/-- The information as the cost of growing the common part to the last window. -/
theorem info_right (v : Vacuum ξ) (hM : Seamless M) (h : Crossed F G) :
    info ξ M F G = chargeAt ξ (M (F ∩ G)) (M G) (M (F \ closure G)) := by
  have hg := h.symm.glue hM
  rw [inter_comm] at hg
  rw [info, amount, UniqueCFT.Entropy.Sweep.Curve.charge,
    swap v (outer_matrix hM h.first h.first_bounded G) (outer_matrix hM h.last h.last_bounded F)
      (apart_outer hM inter_subset_right F).symm
      ((apart_outer hM sdiff_subset G)) (apart_outer hM inter_subset_left G), ← hg]

theorem info_symm (v : Vacuum ξ) (hM : Seamless M) (h : Crossed F G) :
    info ξ M F G = info ξ M G F := by
  rw [info_right v hM h, info_left hM h.symm, inter_comm]

/-- Growing the first window in two steps. In the second step the part
gained before belongs to the common part. -/
theorem info_chain (v : Vacuum ξ) (hM : Seamless M) (h : Crossed F G) (h₁ : Crossed E G)
    (h₂ : Crossed F (E ∪ G)) (he : E ⊆ F) (hb : F ∩ G ⊆ E) :
    info ξ M F G = info ξ M E G + info ξ M F (E ∪ G) := by
  have hb₁ : F ∩ G = E ∩ G :=
    Subset.antisymm (subset_inter hb inter_subset_right) (inter_subset_inter_left G he)
  have hb₂ : F ∩ (E ∪ G) = E := by
    rw [inter_union_distrib_left, inter_eq_right.mpr he]
    exact union_eq_left.mpr hb
  let X := M (G \ closure F)
  have hX : Approximable X := outer_matrix hM h.last h.last_bounded F
  have hF : Apart (M F) X := apart_outer hM Subset.rfl G
  have hE : Apart (M E) X := apart_outer hM he G
  have hG : M G = join (M (E ∩ G)) X := by
    have hg := h.symm.glue hM
    rwa [inter_comm, hb₁] at hg
  have hU : M (E ∪ G) = join (M E) X := by
    refine le_antisymm ((hM.union_le h₁.first h.last h₁.first_bounded h.last_bounded).trans ?_)
      (join_le.mpr ⟨hM.planar.isotone subset_union_left,
        hM.planar.isotone (sdiff_subset.trans subset_union_right)⟩)
    rw [hG]
    exact join_le.mpr ⟨le_join_left ..,join_le.mpr
      ⟨(hM.planar.isotone inter_subset_left).trans (le_join_left ..),le_join_right ..⟩⟩
  rw [info_left hM h, v.charge_inclusion (hM.planar.isotone hb) (hM.planar.isotone he) hF hX]
  congr 1
  · rw [info_right v hM h₁, hb₁, h₁.glue hM, hG]
    refine swap v (outer_matrix hM h₁.first h₁.first_bounded G) hX
      (apart_outer hM inter_subset_right E).symm ?_ (hE.mono (hM.planar.isotone inter_subset_left) le_rfl)
    exact hE.mono (hM.planar.isotone sdiff_subset) le_rfl
  · rw [info_right v hM h₂, h₂.glue hM, hb₂, hU]
    refine swap v (outer_matrix hM h₂.first h₂.first_bounded (E ∪ G)) hX
      (apart_outer hM subset_union_left F).symm ?_ hE
    exact hF.mono (hM.planar.isotone sdiff_subset) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
