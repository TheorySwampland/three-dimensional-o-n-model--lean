module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Partition.Input

/-! Tensorizing the mixed bounds on one physical side over the parts of an arbitrary
partition of endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Block

open Finset
open MeasureTheory
open Price (mem_coarse factor)
open Price renaming coarse → cutTo
open Mixed (mass bill Fixed)

variable {ι : Type} [DecidableEq ι] {D A C : Finset ι}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B Y : ℝ} {W n : ℕ}

variable {g : ℕ} {π : Finpartition D}

/-- The product of the bounds for the pieces on side `A`. -/
def sidePrice (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n W : ℕ) (Y : ℝ)
    (π : Finpartition D) (A C : Finset ι) (x : ↥(cutTo A D) → Site) : ℝ :=
  ∏ P : ↥π.parts, factor i j ν n W Y (cutTo (cutTo C P.1) (cutTo A P.1)) (piece π A x P)

theorem sidePrice_nonneg (hY : 0 ≤ Y) (π : Finpartition D) (A C : Finset ι)
    (x : ↥(cutTo A D) → Site) : 0 ≤ sidePrice i j ν n W Y π A C x :=
  prod_nonneg fun _ _ => Price.factor_nonneg hY _ _

theorem Input.side_mass (h : Input i j ν n W g B Y) (hd : #D ≤ n)
    (π : Finpartition D) {Z : Type} [DecidableEq Z] {X : Finset (↥(cutTo A D) → Site)}
    {p : (↥(cutTo A D) → Site) → Z} (hf : Fixed X p (cutTo (cutTo C D) (cutTo A D)))
    (o : ↥(cutTo A D) → Site) (hx : ∀ x ∈ X, ∀ a c, |(x a c:ℝ) - o a c| ≤ W) :
    mass X p (sidePrice i j ν n W Y π A C) ^ 2 ≤
      bill B W Y n #(cutTo A D) #(cutTo (cutTo C D) (cutTo A D)) := by
  classical
  let co := fun P : ↥π.parts => cutTo (cutTo C P.1) (cutTo A P.1)
  let V := fun P : ↥π.parts => ↥(cutTo A P.1) → Site
  let U := fun P : ↥π.parts => X.image (fun x => piece π A x P)
  let F := fun P : ↥π.parts => factor i j ν n W Y (co P)
  let q := fun P : ↥π.parts => key (co P)
  refine le_trans (Mixed.mass_product_sq (V := V) (Y := V) (q := q) (U := U) (G := F)
    (piece π A) (fun x hx P => mem_image_of_mem _ hx) (piece_injective π A).injOn
    (fun x hx y hy he P => piece_fixed hf π hx hy he P)
    (fun _ _ => by rw [sidePrice,abs_prod])) ?_
  rw [← prod_bill π A C]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun P _ => ?_
  have hl : Fintype.card ↥(cutTo A P.1) ≤ n := by
    rw [Fintype.card_coe, card_coarse]
    exact (card_le_card (inter_subset_left.trans (π.subset P.2))).trans hd
  have he := h.square ↥(cutTo A P.1) (V P) hl (U P) (q P) (co P) (piece π A o P)
    (key_fixed _ _) fun x h' a c => by
      obtain ⟨z,hz,rfl⟩ := mem_image.1 h'
      exact hx z hz (includePart π A P a) c
  rw [Fintype.card_coe] at he
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Block
end
