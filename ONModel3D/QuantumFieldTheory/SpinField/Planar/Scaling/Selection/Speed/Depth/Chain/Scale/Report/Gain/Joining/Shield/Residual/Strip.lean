module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Word

/-! A deleted microscopic product contains exactly the remaining factors, with no price on any site outside the domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw


open Finset
open scoped Classical
open Recovery.Letter (Word)
open Translation (Tilt Positive)
open Translation.Attach (sheet)

variable {B : Type} [MeasurableSpace B] {m : ℕ} {T : Tilt (Word B m)} {t : ℝ}
    {W Z : Finset Site}

def priceAt (T : Tilt (Word B m)) (t : ℝ) (W : Finset Site)
    (z : ↥T.zone) (w : Word B m) :=
  if z.val ∈ W then Precision.Chart.price T t z.val w else 1

theorem strip_value (ht : Positive T t) (hw : W ⊆ T.zone) (x : ↥T.zone → Word B m) :
    ((∏ i, priceAt T t W i (x i) : ℝ) : ℂ) = sheet T t W x := by
  rw [sheet,Finset.prod_apply]
  simp only [priceAt,← prod_filter,Complex.ofReal_prod]
  refine prod_bij (fun i _ => i.val) (fun _ hi => (mem_filter.mp hi).2)
    (fun _ _ _ _ hij => Subtype.ext hij) (fun i hi =>
      ⟨⟨i,hw hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩) ?_
  intro i hi
  change ((1 + T.u i.val (x i) t).re : ℂ) = 1 + Translation.Vacuum.initial T t i.val x
  rw [Translation.Vacuum.initial,dite_eq_left i.property]
  apply Complex.ext
  · rfl
  simp [(ht i.val i.property _).1]

def retained (T : Tilt (Word B m)) (D : Finset ↥Z) :=
  T.zone \ D.image Subtype.val

theorem price_set (h : T.zone ⊆ Z) (D : Finset ↥Z)
    (f : Site → ℝ) (hf : ∀ i ∉ T.zone, f i = 1) :
    ∏ z ∈ Dᶜ, f z.val = ∏ z : ↥T.zone, if z.val ∈ retained T D then f z.val else 1 := by
  rw [← prod_filter]
  let V := (Dᶜ).filter (fun z => z.val ∈ T.zone)
  have hh : ∏ z ∈ V, f z.val = ∏ z ∈ Dᶜ, f z.val :=
    prod_subset (filter_subset ..) (fun i hi ho => hf i.val fun hh => ho (mem_filter.mpr ⟨hi,hh⟩))
  rw [← hh]
  refine prod_bij (fun i hi => ⟨i.val,(mem_filter.mp hi).2⟩) ?_
    (fun _ _ _ _ hij => Subtype.ext (congrArg (fun i : ↥T.zone => i.val) hij)) ?_ (fun _ _ => rfl)
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨(mem_filter.mp hi).2,?_⟩⟩
    intro he
    obtain ⟨j,hj,hji⟩ := mem_image.mp he
    exact (mem_compl.mp (mem_filter.mp hi).1) ((Subtype.ext hji : j = i) ▸ hj)
  intro i hi
  refine ⟨⟨i.val,h i.property⟩,mem_filter.mpr ⟨mem_compl.mpr fun hh => ?_,i.property⟩,rfl⟩
  exact (mem_sdiff.mp (mem_filter.mp hi).2).2 (mem_image.mpr ⟨_,hh,rfl⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
