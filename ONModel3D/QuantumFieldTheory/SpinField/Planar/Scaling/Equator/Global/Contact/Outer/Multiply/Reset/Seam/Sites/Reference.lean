module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Seam.Sites.Law

/-! A digit reference remains the same operator when the core and rim
are each read in their split coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset.Seam.Sites

open MeasureTheory Matrix UniqueCFT.Entropy Loop.Time.Light
open Plane (block Bit)
open Plane.Bridge (Config)
open Entry (Head Rim head rim observe)
open Recovery.Block.Variation (cell)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

private theorem cell_reindex {L K : Type} (e : L ≃ K) (q : Config → L) (x : L) :
    cell (e ∘ q) (e x) = cell q x := by
  ext σ
  simp only [cell,Set.mem_ofPred_eq,Function.comp_apply,e.injective.eq_iff]

private theorem kernel_reindex {L K L' K' : Type} (μ : Measure Config) (f : L ≃ L') (g : K ≃ K')
    (q : Config → L × K) (x : L) (u : K) :
    Clamp.kernel μ ((f.prodCongr g) ∘ q) (g u) (f x) = Clamp.kernel μ q u x := by
  rw [Clamp.kernel,Clamp.kernel]
  change μ.real (cell ((f.prodCongr g) ∘ q) ((f.prodCongr g) (x,u))) /
    μ.real (cell (g ∘ Prod.snd ∘ q) (g u)) = _
  rw [cell_reindex,cell_reindex]

private theorem reference_project (ν : ProbabilityMeasure Config) {A P : Finset Sweep.Site}
    (ha : A ⊆ P) (k : ℕ) (F : Finset Bit) {L K : Type} [Fintype L] [Fintype K] [DecidableEq K]
    [MeasurableSpace L] [MeasurableSpace K] [MeasurableSingletonClass L] [MeasurableSingletonClass K]
    (f : Pattern (block k A) ≃ L) (g : Rim A P k ≃ K) :
    let e := (Mutual.subsetSplit (Plane.block_mono (le_refl k) ha)).trans (f.prodCongr g)
    referenceAt ν ha k = Matrix.reindex e.symm e.symm
      (project (Clamp.joint ν.toMeasure ((f.prodCongr g) ∘ head A P k) (observe F))) := by
  let c := Mutual.subsetSplit (Plane.block_mono (le_refl k) ha)
  let e := c.trans (f.prodCongr g)
  let q := (f.prodCongr g) ∘ head A P k
  have hq : Measurable q := (measurable_of_countable (f.prodCongr g)).comp (Entry.measurable_head _ _ _)
  have hk := Clamp.kernel_eq ν.toMeasure hq (Entry.measurable_observe F)
  ext w w'
  change controlledReference (Clamp.kernel ν.toMeasure (head A P k)) (c w) (c w') =
    project (Clamp.joint ν.toMeasure q (observe F)) (e w) (e w')
  simp only [controlledReference,project,controlled_apply,e,Equiv.trans_apply,Equiv.prodCongr_apply,
    Prod.map,g.injective.eq_iff]
  split_ifs
  · simp only [Clamp.reference,Matrix.map_apply,Matrix.of_apply,realOuter,hk,q,kernel_reindex,Complex.ofReal_mul]
  · rfl

variable (ν : ProbabilityMeasure Config) {B A P : Finset Sweep.Site}
    (hBA : B ⊆ A) (hAP : A ⊆ P) (k : ℕ) (F : Finset Bit)

theorem large_reference :
    let e := coordinates hBA hAP k
    referenceAt ν hAP k = Matrix.reindex e.symm e.symm (large (siteTable ν hBA hAP k F)) :=
  reference_project ν hAP k F (inCore hBA k) (Equiv.refl _)

theorem small_reference :
    let e := coordinates hBA hAP k
    referenceAt ν (hBA.trans hAP) k = Matrix.reindex e.symm e.symm (small (siteTable ν hBA hAP k F)) := by
  let e := coordinates hBA hAP k
  let f := Equiv.prodAssoc (Pattern (block k B)) (Rim B A k) (Rim A P k)
  let g := Clamp.Inner.Sites.rimCoordinates hBA hAP k
  rw [small,augment_siteTable]
  exact reference_project ν (hBA.trans hAP) k F (Equiv.refl _) g

theorem siteRow_cell (w : Head B A k × Rim A P k) :
    cell (siteRow hBA hAP k) w = cell (head A P k) ((inCore hBA k).symm w.1,w.2) := by
  rcases w with ⟨w,z⟩
  ext σ
  change ((inCore hBA k) (observe (block k A) σ),rim A P k σ) = (w,z) ↔
    (observe (block k A) σ,rim A P k σ) = ((inCore hBA k).symm w,z)
  constructor
  · intro h
    exact Prod.ext ((Equiv.eq_symm_apply _).mpr (congrArg Prod.fst h)) (congrArg (fun w : Head B A k × Rim A P k => w.2) h)
  · intro h
    exact Prod.ext ((Equiv.eq_symm_apply _).mp (congrArg Prod.fst h)) (congrArg (fun w : Head A P k => w.2) h)

theorem tvError_eq_exterior {I : Type} [DecidableEq I] (a : Head A P k → I) :
    tvError (siteTable ν hBA hAP k F) (siteLabel hBA k a) =
      Entry.left ν.toMeasure (head A P k) (observe F) (Label.tag a) := by
  let e := (inCore hBA k).symm.prodCongr (Equiv.refl (Rim A P k))
  let p := siteTable ν hBA hAP k F
  let q := Clamp.joint ν.toMeasure (head A P k) (observe F)
  let b := siteLabel hBA k a
  have he (w : Head B A k × Rim A P k) (r : Pattern F) : p w r = q (e w) r := by
    change ν.toMeasure.real (cell (siteRow hBA hAP k) w ∩ cell (observe F) r) =
      ν.toMeasure.real (cell (head A P k) (e w) ∩ cell (observe F) r)
    rw [siteRow_cell hBA hAP k]
    rfl
  have hrow : Clamp.row p = Clamp.row q ∘ e := by
    funext w
    simp only [Clamp.row,he,Function.comp_apply]
  have hm (f : Head A P k → ℝ) (c : I × Rim A P k) :
      Redraw.mass (Label.tag b) (f ∘ e) c = Redraw.mass (Label.tag a) f c := by
    simp only [Redraw.mass,Redraw.fiber,Finset.sum_filter]
    exact e.sum_comp (fun w => if Label.tag a w = c then f w else 0)
  rw [Entry.left_joint _ (Entry.measurable_observe F) _ (p := fun w => q w.1 w.2) (fun _ _ => rfl),
    Fintype.sum_prod_type_right]
  change (∑ r, ∑ w, |p w r - Redraw.redrawLeft (Label.tag b) (Clamp.row p) (fun x => p x.1 x.2) (w,r)|) = _
  refine Finset.sum_congr rfl fun r _ => ?_
  change _ = ∑ w : Head A P k, |q w r - Redraw.redrawLeft (Label.tag a) (Clamp.row q) (fun x => q x.1 x.2) (w,r)|
  rw [← e.sum_comp (fun w => |q w r - Redraw.redrawLeft (Label.tag a) (Clamp.row q) (fun x => q x.1 x.2) (w,r)|)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [he w r,hrow]
  change |q (e w) r - (Clamp.row q (e w) / Redraw.mass (Label.tag b) (Clamp.row q ∘ e) (Label.tag b w)) *
      Redraw.mass (Label.tag b) (fun x => p x r) (Label.tag b w)| = _
  rw [hm,show (fun x => p x r) = (fun x => q x r) ∘ e from funext fun x => he x r,hm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset.Seam.Sites
end
