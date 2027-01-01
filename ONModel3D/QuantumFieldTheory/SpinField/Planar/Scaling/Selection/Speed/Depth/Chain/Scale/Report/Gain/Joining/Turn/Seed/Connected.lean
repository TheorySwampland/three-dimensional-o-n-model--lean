module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Token

/-! The rotate-and-restrict action preserves the lattice contact
condition and gives a bijection on every class of equal-size subsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed

open Finset
open scoped Classical

open Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Slot (price)
open Support (Fiber)

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ a : Wide}
    {X Y : Finset Site} {g : Group3}
    {D : Insertion F u r X η θ B} {E : Insertion F u r Y η θ B}
    {n k : ℕ}

open Precision.Count (Connected)
open Recovery.Letter.Restart.Symmetry (Signed)

variable {H : ℝ}

theorem length (g : Group3) (i j : Site) : ‖site g.1 i - site g.1 j‖ ≤ ‖i-j‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro k
  have h := norm_le_pi_norm (i-j) ((g.1⁻¹).perm k)
  change ‖(g.1⁻¹).pull Neg.neg i k - (g.1⁻¹).pull Neg.neg j k‖ ≤ _
  simp only [Signed.pull,Signed.twist]
  split
  · rw [neg_sub_neg,norm_sub_rev]
    exact h
  exact h

theorem reverse_image (g : Group3) (S : Finset Site) :
    (S.image (site g.1)).image (site (g⁻¹).1) = S := by
  simp [image_image,Function.comp_def]

theorem connected (g : Group3) (h : Connected H X) :
    Connected H (X.image (site g.1)) := by
  refine ⟨h.1.image _,fun U V hu hv he => ?_⟩
  have hh := congrArg (Finset.image (site (g⁻¹).1)) he
  rw [reverse_image,image_union] at hh
  obtain ⟨i,hi,j,hj,hij⟩ := h.2 _ _ (hu.image _) (hv.image _) hh
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  refine ⟨x,hx,y,hy,?_⟩
  simpa using (length g _ _).trans hij

theorem connected_iff (e : X.image (site g.1) = Y) : Connected H Y ↔ Connected H X := by
  subst Y
  exact ⟨fun h => (reverse_image g X) ▸ connected g⁻¹ h,connected g⟩

def subsets (e : X.image (site g.1) = Y) (l : ℕ) :
    ↥(X.powersetCard l) ≃ ↥(Y.powersetCard l) where
  toFun P := ⟨P.val.image (site g.1),mem_powersetCard.mpr
    ⟨(image_mono (site g.1) (mem_powersetCard.mp P.property).1).trans (by rw [e]),
      (card_image_of_injective _ (site g.1).injective).trans (mem_powersetCard.mp P.property).2⟩⟩
  invFun Q := ⟨Q.val.image (site (g⁻¹).1),mem_powersetCard.mpr
    ⟨(image_mono (site (g⁻¹).1) (mem_powersetCard.mp Q.property).1).trans
      (by rw [← e,reverse_image]),
      (card_image_of_injective _ (site (g⁻¹).1).injective).trans (mem_powersetCard.mp Q.property).2⟩⟩
  left_inv P := Subtype.ext (reverse_image g P.val)
  right_inv Q := Subtype.ext (by simpa using reverse_image g⁻¹ Q.val)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed
end
