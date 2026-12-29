module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Seam.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Sites.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Sites.Forecast.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Digit

/-! The two seam records are the true finite spin readings. Their forecasts
are conditional expectations on the corresponding digit tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset.Seam.Sites

open MeasureTheory Matrix UniqueCFT.Entropy Loop.Time.Light
open Plane (block Bit)
open Plane.Bridge (Config)
open Entry (Head Rim head rim observe)
open Recovery.Block.Variation (cell)
open Redraw (flag)
open scoped MeasureTheory

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable (ν : ProbabilityMeasure Config) {B A P : Finset Sweep.Site}
    (hBA : B ⊆ A) (hAP : A ⊆ P) (k : ℕ)

abbrev coordinates := Clamp.Inner.Sites.coreCoordinates hBA hAP k

def siteRow (σ : Config) : Head B A k × Rim A P k := coordinates hBA hAP k (observe (block k P) σ)

theorem measurable_siteRow : Measurable (siteRow hBA hAP k) :=
  (measurable_of_countable (coordinates hBA hAP k)).comp (Entry.measurable_observe _)

def siteTable (F : Finset Bit) : Seam.Table (Pattern (block k B)) (Rim B A k) (Rim A P k) (Pattern F) :=
  Clamp.joint ν.toMeasure (siteRow hBA hAP k) (observe F)

theorem siteTable_nonneg (F : Finset Bit) (w : Head B A k × Rim A P k) (r : Pattern F) :
    0 ≤ siteTable ν hBA hAP k F w r := measureReal_nonneg

abbrev inCore := Mutual.subsetSplit (Plane.block_mono (le_refl k) hBA)

def siteLabel {I : Type} (a : Head A P k → I) (w : Head B A k × Rim A P k) : I :=
  a ((inCore hBA k).symm w.1,w.2)

theorem siteLabel_read {I : Type} (a : Head A P k → I) (σ : Config) :
    siteLabel hBA k a (siteRow hBA hAP k σ) = a (head A P k σ) := by
  change a ((inCore hBA k).symm ((inCore hBA k) (observe (block k A) σ)),rim A P k σ) = _
  rw [Equiv.symm_apply_apply]
  rfl

def smallRow (σ : Config) : Pattern (block k B) × (Rim B A k × Rim A P k) :=
  (Equiv.prodAssoc _ _ _) (siteRow hBA hAP k σ)

theorem measurable_smallRow : Measurable (smallRow hBA hAP k) :=
  (measurable_of_countable (Equiv.prodAssoc _ _ _)).comp (measurable_siteRow hBA hAP k)

theorem augment_siteTable (F : Finset Bit) : augment (siteTable ν hBA hAP k F) =
    Clamp.joint ν.toMeasure (smallRow hBA hAP k) (observe F) := by
  ext w z
  change ν.toMeasure.real (cell (siteRow hBA hAP k) ((w.1,w.2.1),w.2.2) ∩ cell (observe F) z) = _
  congr 1
  ext σ
  simp only [cell,Set.mem_ofPred_eq,Set.mem_inter_iff,smallRow,← (Equiv.prodAssoc _ _ _).injective.eq_iff]
  rfl

private theorem smallRim_comap :
    MeasurableSpace.comap (Prod.snd ∘ smallRow hBA hAP k) inferInstance =
      Plane.Bridge.Bits.table (block k (P \ B)) := by
  let e := Clamp.Inner.Sites.rimCoordinates hBA hAP k
  have he : Measurable e := measurable_of_countable e
  have hes : Measurable e.symm := measurable_of_countable e.symm
  rw [← Entry.rim_comap]
  apply le_antisymm
  · exact (he.comp (comap_measurable (rim B P k))).comap_le
  · have h : e.symm ∘ (Prod.snd ∘ smallRow hBA hAP k) = rim B P k := by
      funext σ
      exact e.symm_apply_apply (rim B P k σ)
    exact h ▸ (hes.comp (comap_measurable (Prod.snd ∘ smallRow hBA hAP k))).comap_le

private theorem label_average {L K E I : Type} [Fintype L] [Fintype K] [Fintype E]
    [DecidableEq K] [DecidableEq I] [MeasurableSpace L] [MeasurableSpace K] [MeasurableSpace E]
    [MeasurableSingletonClass L] [MeasurableSingletonClass K] [MeasurableSingletonClass E]
    {q : Config → L × K} {g : Config → E} (hq : Measurable q) (hg : Measurable g) (a : L × K → I) (i : I) :
    ν.toMeasure[(fun σ => flag i (a (q σ))) | MeasurableSpace.comap (Prod.snd ∘ q) inferInstance] =ᵐ[ν.toMeasure]
      fun σ => labelMass (Clamp.row (Clamp.joint ν.toMeasure q g)) a (q σ).2 i := by
  filter_upwards [kernel_forecast ν.toMeasure hq (flag i ∘ a)] with σ hσ
  refine hσ.trans ?_
  unfold labelMass Clamp.mass
  have h : conditional (Clamp.row (Clamp.joint ν.toMeasure q g)) = Clamp.kernel ν.toMeasure q :=
    Clamp.kernel_eq ν.toMeasure hq hg
  rw [h]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases he : a (x,(q σ).2) = i <;> simp [flag,he]

variable {I : Type} [DecidableEq I] (a : Head A P k → I)

theorem labelLarge_forecast (F : Finset Bit) (i : I) :
    ν.toMeasure[(fun σ => flag i (a (head A P k σ))) | Plane.Bridge.Bits.table (block k (P \ A))] =ᵐ[ν.toMeasure]
      fun σ => labelLarge (siteTable ν hBA hAP k F) (siteLabel hBA k a) (rim A P k σ) i := by
  have hf : (fun σ => flag i (siteLabel hBA k a (siteRow hBA hAP k σ))) = fun σ => flag i (a (head A P k σ)) :=
    funext fun σ => congrArg (flag i) (siteLabel_read hBA hAP k a σ)
  rw [← hf,← Entry.rim_comap]
  exact label_average ν (measurable_siteRow hBA hAP k) (Entry.measurable_observe F) (siteLabel hBA k a) i

theorem labelSmall_forecast (F : Finset Bit) (i : I) :
    ν.toMeasure[(fun σ => flag i (a (head A P k σ))) | Plane.Bridge.Bits.table (block k (P \ B))] =ᵐ[ν.toMeasure]
      fun σ => labelSmall (siteTable ν hBA hAP k F) (siteLabel hBA k a) (rim B A k σ) (rim A P k σ) i := by
  have hf : (fun σ => flag i (liftLabel (siteLabel hBA k a) (smallRow hBA hAP k σ))) =
      fun σ => flag i (a (head A P k σ)) := funext fun σ => congrArg (flag i) (siteLabel_read hBA hAP k a σ)
  rw [← hf,← smallRim_comap hBA hAP k]
  have hread (σ : Config) : (smallRow hBA hAP k σ).2 = (rim B A k σ,rim A P k σ) := rfl
  simpa only [labelSmall,augment_siteTable,hread] using
    label_average ν (measurable_smallRow hBA hAP k) (Entry.measurable_observe F) (liftLabel (siteLabel hBA k a)) i

theorem forecastError_eq [Fintype I] (F : Finset Bit) :
    forecastError (siteTable ν hBA hAP k F) (siteLabel hBA k a) =
      ∑ i, ∫ σ, ((ν.toMeasure[(fun σ => flag i (a (head A P k σ))) | Plane.Bridge.Bits.table (block k (P \ B))]) σ -
        (ν.toMeasure[(fun σ => flag i (a (head A P k σ))) | Plane.Bridge.Bits.table (block k (P \ A))]) σ)^2 ∂ν.toMeasure := by
  let p := siteTable ν hBA hAP k F
  let d (i : I) (w : Head B A k × Rim A P k) := (delta p (siteLabel hBA k a) w.1.2 w.2 i)^2
  change (∑ w, Clamp.row p w * ∑ i, d i w) = _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  let b := ν.toMeasure[(fun σ => flag i (a (head A P k σ))) | Plane.Bridge.Bits.table (block k (P \ B))]
  let c := ν.toMeasure[(fun σ => flag i (a (head A P k σ))) | Plane.Bridge.Bits.table (block k (P \ A))]
  have he : (fun σ => d i (siteRow hBA hAP k σ)) =ᵐ[ν.toMeasure] fun σ => (b σ - c σ)^2 := by
    filter_upwards [labelSmall_forecast ν hBA hAP k a F i,labelLarge_forecast ν hBA hAP k a F i] with σ hs hl
    change b σ = _ at hs
    change c σ = _ at hl
    rw [hs,hl]
    rfl
  refine Eq.trans ?_ (integral_congr_ae he)
  rw [Recovery.Relay.Label.finite_integral (measurable_siteRow hBA hAP k) (d i)]
  exact Finset.sum_congr rfl fun w _ => by
    rw [show Clamp.row p w = _ from Clamp.row_joint ν.toMeasure _ (Entry.measurable_observe F) w,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset.Seam.Sites
end
