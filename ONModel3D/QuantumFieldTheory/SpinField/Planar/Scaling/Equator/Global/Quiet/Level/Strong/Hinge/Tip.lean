module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Frame

/-! Deleting the small region where the two ends move in opposite
directions. Fill the deleted region to the entire cap in a small
ball and change to the complementary side of the true circle. -/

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

theorem divide (m : Seamless 𝓜) (hx : IsOpen X) (ha : IsOpen A)
    (hs : Seam 𝓜 (frontier A)) :
    𝓜 X ≤ join (𝓜 (X ∩ A)) (𝓜 (X \ closure A)) := by
  rw [← union_net m (hx.inter ha) (hx.sdiff isClosed_closure),hs.unbounded m hx]
  refine m.planar.isotone fun z hz => ?_
  by_cases hc : z ∈ closure A
  · exact .inl ⟨hz.1,interior_subset (by_contra fun h => hz.2 ⟨hc,h⟩)⟩
  exact .inr ⟨hz.1,hc⟩

theorem divide_out (m : Seamless 𝓜) (hx : IsOpen X) (ha : IsOpen A)
    (hs : Seam 𝓜 (frontier A)) :
    𝓜 X ≤ join (𝓜 (X ∩ A)) (𝓜 (exterior A)) :=
  (divide m hx ha hs).trans (join_mono le_rfl (m.planar.isotone fun _ hz => hz.2))

theorem outside_disjoint (A : Set ℂ) : Disjoint (exterior A) A :=
  Set.disjoint_left.mpr fun _ h h' => h (subset_closure h')

/-- The small ball R is centered at one fixed end. The condition
has side D within the frame F. -/
structure Tip (M : Set ℂ → VonNeumannAlgebra H) (D F R : Set ℂ) : Prop where
  side : IsOpen D
  frame : IsOpen F
  hole : IsOpen R
  bounded : Bornology.IsBounded F
  seam : Seam M (frontier D)
  rim : Seam M (frontier F)
  tip : Seam M (frontier R)
  dual : DualAt M ((D ∩ F) \ closure R)

variable (p : Tip (planeNet G.net) D F R)

include p in
theorem Tip.cover (m : Seamless 𝓜) :
    𝓜 (exterior ((D ∩ F) \ closure R)) ≤
      join (join (𝓜 (exterior D ∩ F)) (𝓜 (exterior F))) (𝓜 (D ∩ F ∩ R)) := by
  rw [← union_net m ((exterior_open _).inter p.frame) (exterior_open _),
    ← union_net m (((exterior_open _).inter p.frame).union (exterior_open _))
      ((p.side.inter p.frame).inter p.hole),
    ((p.seam.union p.rim).union p.tip).unbounded m (exterior_open _)]
  refine m.planar.isotone fun z hz => ?_
  by_cases hf : z ∈ closure F
  · have hi : z ∈ F := interior_subset (by_contra fun h => hz.2 (.inl (.inr ⟨hf,h⟩)))
    by_cases hd : z ∈ closure D
    · have hd' : z ∈ D := interior_subset (by_contra fun h => hz.2 (.inl (.inl ⟨hd,h⟩)))
      have hr : z ∈ closure R :=
        by_contra fun h => hz.1 (subset_closure ⟨⟨hd',hi⟩,h⟩)
      exact .inr ⟨⟨hd',hi⟩,interior_subset (by_contra fun h => hz.2 (.inr ⟨hr,h⟩))⟩
    exact .inl (.inl ⟨hd,hi⟩)
  exact .inl (.inr hf)

variable [TopologicalSpace.SeparableSpace H]

include p in
theorem Tip.restore (m : Seamless 𝓜) (v : Vacuum x)
    (hu : (D ∩ F) \ closure R ⊆ U) (hd : U ⊆ D ∩ F)
    (ho : IsOpen A) (ha : A ⊆ D ∩ F) (hs : Disjoint U A) :
    chargeAt x (𝓜 U) (join (𝓜 U) (𝓜 (exterior F))) (𝓜 A) ≤
      chargeAt x (𝓜 ((D ∩ F) \ closure R)) (join (𝓜 ((D ∩ F) \ closure R)) (𝓜 (exterior F)))
        (𝓜 (D ∩ F ∩ R)) := by
  have hm := m.planar
  have he := divide m (p.side.inter p.frame) p.hole p.tip
  rw [join_comm] at he
  have hg : Disjoint ((D ∩ F) \ closure R) (D ∩ F ∩ R) :=
    Set.disjoint_left.mpr fun _ h h' => h.2 (subset_closure h'.2)
  have hr := hm.locality (outside_disjoint F).symm
  refine complete_tip v (open_matrix hm (planeNet_openLimit _) (exterior_open _))
    (open_matrix hm (planeNet_openLimit _) ho)
    (open_matrix hm (planeNet_openLimit _) ((p.side.inter p.frame).inter p.hole))
    (hm.isotone hu) ((join_le.mpr ⟨hm.isotone hd,hm.isotone ha⟩).trans he)
    (hm.locality hs) (hm.locality hg) ?_
  exact hr.mono (join_le.mpr ⟨hm.isotone (sdiff_subset.trans inter_subset_right),
    hm.isotone (inter_subset_left.trans inter_subset_right)⟩) le_rfl

include p in
theorem Tip.charge (m : Seamless 𝓜) (v : Vacuum x) (g : Vacuum G.vacuum)
    (hc : ∀ W, IsOpen W → Set.Nonempty W → Cyclic (𝓜 W) G.vacuum)
    (hu : (D ∩ F) \ closure R ⊆ U) (hd : U ⊆ D ∩ F)
    (ho : IsOpen A) (ha : A ⊆ D ∩ F) (hs : Disjoint U A) :
    chargeAt x (𝓜 U) (join (𝓜 U) (𝓜 (exterior F))) (𝓜 A) ≤
      frameCharge x 𝓜 (exterior D) F (D ∩ F ∩ R) := by
  have hm := m.planar
  have hb : D ∩ F ∩ R ⊆ F := inter_subset_left.trans inter_subset_right
  have ht := hm.spatial_test (m.cover 1 one_pos) hc ((p.side.inter p.frame).inter p.hole)
    (p.bounded.subset hb)
  have hi := hm.locality (outside_disjoint D)
  have hf := hm.locality (outside_disjoint F)
  have hx := hi.mono (hm.isotone (show exterior D ∩ F ⊆ exterior D from inter_subset_left))
    (hm.isotone (show D ∩ F ∩ R ⊆ D from inter_subset_left.trans inter_subset_left))
  have hq := hx.join_left (hf.mono le_rfl (hm.isotone hb))
  have hn := hm.locality (show Disjoint ((D ∩ F) \ closure R) (D ∩ F ∩ R) from
    Set.disjoint_left.mpr fun _ h h' => h.2 (subset_closure h'.2))
  have hnx : Apart (𝓜 ((D ∩ F) \ closure R)) (𝓜 (exterior D ∩ F)) :=
    hi.symm.mono (hm.isotone (sdiff_subset.trans inter_subset_left)) (hm.isotone inter_subset_left)
  have he := hnx.join_left (hf.mono le_rfl
    (hm.isotone (show exterior D ∩ F ⊆ F from inter_subset_right)))
  have hp' := he.join_right (hn.join_left (hf.mono le_rfl (hm.isotone hb)))
  refine (p.restore m v hu hd ho ha hs).trans
    ((reverse_tip v g ht (cap_le p.dual le_rfl (p.cover m)) hp' hn hq).trans ?_)
  exact chargeAt_le_of_interval v.unit le_rfl (join_mono le_rfl hf) hx
    (hx.join_left (show Apart (𝓜 F).commutant (𝓜 (D ∩ F ∩ R)) from anti (hm.isotone hb)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
end
