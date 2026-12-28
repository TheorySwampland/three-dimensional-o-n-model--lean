module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Truth
import all ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint

/-! Restore common pins when comparing two posterior marginals.
The two compared records see the very same values at the pins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Finset StatisticalMechanics InformationTheory UniqueCFT.Entropy
open Budget.Trial Budget.Trial.Magnetic
open LayerBridge.Exterior (read continuous_read)
open NonGaussian (betaChi)
open scoped ENNReal

variable {U J P Q : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    (ν : Channel.State) (X : ℝ)

def restore (J Q : Finset Site) (p : Sample) (e : Pattern 2 (Q \ J)) :=
  read Q (fillRegion (Q \ J) p.1.1 e)

theorem restore_meas (J Q : Finset Site) (p : Sample) : Measurable (restore J Q p) :=
  (continuous_read Q).measurable.comp (continuous_fill _ _).measurable

theorem restore_eq {V : Finset Site} (U Q : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p q : Sample) (hv : J ⊆ V)
    (hp : ∀ x ∈ J, p.1.1 x = q.1.1 x) :
    Magnetic.reading ν X U V D A p Q =
      (Magnetic.reading ν X U V D A p (Q \ J)).map (restore J Q q) := by
  simp only [Magnetic.reading,state,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (restore_meas ..) (continuous_read _).measurable,
    Measure.map_map (continuous_read _).measurable (continuous_fill _ _).measurable,
    Measure.map_map ((restore_meas ..).comp (continuous_read _).measurable)
      (continuous_fill _ _).measurable]
  apply congrArg (fun f => Measure.map f _)
  funext e i
  by_cases h : i.val ∈ J
  · simp [Function.comp_def,restore,LayerBridge.Exterior.read,fillRegion,i.property,h,hv h,hp _ h]
  simp [Function.comp_def,restore,LayerBridge.Exterior.read,fillRegion,i.property,h]

theorem hidden_part (hQ : Q ⊆ U) (hP : Disjoint P Q) (J : Finset Site) :
    Q \ J ⊆ U \ (J ∪ P) := by
  intro x hx
  obtain ⟨hq,hj⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨hQ hq, fun h => disjoint_left.mp hP ((mem_union.mp h).resolve_left hj) hq⟩

theorem fiber_kl (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hj : Disjoint J P) (hq : Q ⊆ U) (hp : Disjoint P Q)
    (p : Sample) (e : Pattern 2 P) :
    klDiv ((refined ν X U J D A p P e).toMeasure.map (read Q))
      ((state ν X U J D A p).toMeasure.map (read Q)) ≤
        ENNReal.ofReal (priceOf ν X U J P (Q \ J) D A (fill P (p,e))) := by
  let q := fill P (p,e)
  have he : ∀ x ∈ J, q.1.1 x = p.1.1 x :=
    fun x hx => by simp [q,fill,White.fill,fillRegion,disjoint_left.mp hj hx]
  have h₁ := hidden_part hq hp J
  have h₂ : Q \ J ⊆ U \ J := sdiff_subset_sdiff hq (Subset.refl _)
  have hu : Magnetic.reading ν X U J D A q (Q \ J) =
      Magnetic.reading ν X U J D A p (Q \ J) := by
    rw [reading_eq ν X D A q h₂, reading_eq ν X D A p h₂]
    apply congrArg (Measure.withDensity _)
    exact funext fun z => congrArg ENNReal.ofReal
      (next_on ν X J _ hd ha z q p he (fun _ _ => rfl) (fun _ _ => rfl))
  change klDiv (Magnetic.reading ν X U (J ∪ P) D A q Q)
    (Magnetic.reading ν X U J D A p Q) ≤ ENNReal.ofReal (priceOf ν X U J P (Q \ J) D A q)
  rw [restore_eq ν X U Q D A q p subset_union_left he,
    restore_eq ν X U Q D A p p (Subset.refl _) (fun _ _ => rfl),
    ← priceOf_eq ν X D A q h₁,hu]
  exact klDiv_map_le _ _ (restore_meas ..)

theorem integrate_read {f : Sample → ℝ≥0∞} (hν : ResamplesWindow betaChi U ν)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hf : Measurable f) (ho : On (J ∪ P) D A f) :
    (∫⁻ p, ∫⁻ e, f (fill P (p,e)) ∂Magnetic.reading ν X U J D A p P
      ∂Magnetic.law ν X A) = ∫⁻ p, f p ∂Magnetic.law ν X A := by
  have hU : On U D A f :=
    fun p q hs => ho p q (fun i hi => hs i (union_subset hj hp hi))
  have ht : Measurable fun u => f (replaceState u) := hf.comp measurable_replaceState
  rw [← lintegral_resample X hν hj hd ha hf hU, Measure.lintegral_compProd ht]
  refine lintegral_congr fun p => ?_
  have hm : Measurable (fun e => f (fill P (p,e))) :=
    hf.comp ((measurable_fill P).comp measurable_prodMk_left)
  rw [Magnetic.reading, lintegral_map hm (continuous_read P).measurable]
  have hw : Measurable (fun σ => f (replaceState (p,σ))) := ht.comp measurable_prodMk_left
  have ht' : Measurable (fun σ : Channel.Field => f (fill P (p,read P σ))) :=
    hm.comp (continuous_read P).measurable
  change (∫⁻ σ, f (fill P (p,read P σ)) ∂(state ν X U J D A p).toMeasure) =
    ∫⁻ σ, f (replaceState (p,σ)) ∂(state ν X U J D A p).toMeasure
  rw [lintegral_state _ _ _ _ _ _ _ ht',lintegral_state _ _ _ _ _ _ _ hw]
  refine lintegral_congr fun η => congrArg (_ * ·) ?_
  refine ho _ _ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  intro i hi
  by_cases h : i ∈ P
  · simp [fill,White.fill,fillRegion,LayerBridge.Exterior.read,replaceState,h]
  have hm := (mem_union.mp hi).resolve_right h
  simp [fill,White.fill,fillRegion,replaceState,h,hm]

theorem expected_kl (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U) (hp : P ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (h : Disjoint J P) (hq : Q ⊆ U) (ht : Disjoint P Q) :
    (∫⁻ p, ∫⁻ e, klDiv ((refined ν X U J D A p P e).toMeasure.map (read Q))
      ((state ν X U J D A p).toMeasure.map (read Q)) ∂Magnetic.reading ν X U J D A p P
      ∂Magnetic.law ν X A) ≤
    ENNReal.ofReal (cmi (Magnetic.H ν X) (old (truth P)) (labels (White.labels J D) A)
      (old (truth (Q \ J)))) := by
  have hv := hidden_part hq ht J
  let f := fun p => ENNReal.ofReal (priceOf ν X U J P (Q \ J) D A p)
  have hf : Measurable f := (measurable_priceOf ν X D A hv).ennreal_ofReal
  have ho : On (J ∪ P) D A f := fun p q h₁ h₂ h₃ =>
    congrArg ENNReal.ofReal (priceOf_on ν X hv hd ha p q h₁ h₂ h₃)
  obtain ⟨hi,he⟩ := cmi_price X hν hj hp hv hd ha
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun p => priceOf_nonneg ν X D A p hv)]
  refine le_trans ?_ (integrate_read ν X hν hj hp hd ha hf ho).le
  exact lintegral_mono fun p => lintegral_mono fun e => fiber_kl ν X hd ha h hq ht p e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end
