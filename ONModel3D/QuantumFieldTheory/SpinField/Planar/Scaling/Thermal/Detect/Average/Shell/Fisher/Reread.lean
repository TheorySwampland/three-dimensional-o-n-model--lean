module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Reread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Extra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Contrast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Sample
import all ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint

/-! Restore common pins when comparing two posterior marginals, in
every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell Scaling.Equator.Window.Ramp.Shell.Fisher

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics InformationTheory UniqueCFT.Entropy
open Budget.Trial Budget.Trial.Magnetic
open LayerBridge.Exterior (read continuous_read)

open scoped ENNReal

variable {U J P Q : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    (ν : Channel.State) (X : ℝ)

theorem restore_eq {V : Finset Site} (U Q : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p q : Sample) (hv : J ⊆ V)
    (hp : ∀ x ∈ J, p.1.1 x = q.1.1 x) :
    Budget.Trial.Magnetic.reading β ν X U V D A p Q =
      (Budget.Trial.Magnetic.reading β ν X U V D A p (Q \ J)).map (restore J Q q) := by
  simp only [Budget.Trial.Magnetic.reading,Budget.Trial.Magnetic.state,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (restore_meas ..) (LayerBridge.Exterior.continuous_read _).measurable,
    Measure.map_map (LayerBridge.Exterior.continuous_read _).measurable (continuous_fill _ _).measurable,
    Measure.map_map ((restore_meas ..).comp (LayerBridge.Exterior.continuous_read _).measurable)
      (continuous_fill _ _).measurable]
  apply congrArg (fun f => Measure.map f _)
  funext e i
  by_cases h : i.val ∈ J
  · simp [Function.comp_def,restore,LayerBridge.Exterior.read,fillRegion,i.property,h,hv h,hp _ h]
  simp [Function.comp_def,restore,LayerBridge.Exterior.read,fillRegion,i.property,h]

theorem fiber_kl (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hj : Disjoint J P) (hq : Q ⊆ U) (hp : Disjoint P Q)
    (p : Sample) (e : Pattern 2 P) :
    klDiv ((Budget.Trial.Magnetic.refined β ν X U J D A p P e).toMeasure.map (LayerBridge.Exterior.read Q))
      ((Budget.Trial.Magnetic.state β ν X U J D A p).toMeasure.map (LayerBridge.Exterior.read Q)) ≤
        ENNReal.ofReal (priceOf β ν X U J P (Q \ J) D A (fill P (p,e))) := by
  let q := fill P (p,e)
  have he : ∀ x ∈ J, q.1.1 x = p.1.1 x :=
    fun x hx => by simp [q,fill,White.fill,fillRegion,disjoint_left.mp hj hx]
  have h₁ := hidden_part hq hp J
  have h₂ : Q \ J ⊆ U \ J := sdiff_subset_sdiff hq (Subset.refl _)
  have hu : Budget.Trial.Magnetic.reading β ν X U J D A q (Q \ J) =
      Budget.Trial.Magnetic.reading β ν X U J D A p (Q \ J) := by
    rw [Budget.Trial.Magnetic.reading_eq ν X D A q h₂, Budget.Trial.Magnetic.reading_eq ν X D A p h₂]
    apply congrArg (Measure.withDensity _)
    exact funext fun z => congrArg ENNReal.ofReal
      (next_on ν X J _ hd ha z q p he (fun _ _ => rfl) (fun _ _ => rfl))
  change klDiv (Budget.Trial.Magnetic.reading β ν X U (J ∪ P) D A q Q)
    (Budget.Trial.Magnetic.reading β ν X U J D A p Q) ≤ ENNReal.ofReal (priceOf β ν X U J P (Q \ J) D A q)
  rw [restore_eq ν X U Q D A q p subset_union_left he,
    restore_eq ν X U Q D A p p (Subset.refl _) (fun _ _ => rfl),
    ← priceOf_eq ν X D A q h₁,hu]
  exact klDiv_map_le _ _ (restore_meas ..)

theorem integrate_read {f : Sample → ℝ≥0∞} (hν : ResamplesWindow β U ν)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hf : Measurable f) (ho : On (J ∪ P) D A f) :
    (∫⁻ p, ∫⁻ e, f (fill P (p,e)) ∂Budget.Trial.Magnetic.reading β ν X U J D A p P
      ∂Magnetic.law ν X A) = ∫⁻ p, f p ∂Magnetic.law ν X A := by
  have hU : On U D A f :=
    fun p q hs => ho p q (fun i hi => hs i (union_subset hj hp hi))
  have ht : Measurable fun u => f (replaceState u) := hf.comp measurable_replaceState
  rw [← lintegral_resample X hν hj hd ha hf hU, Measure.lintegral_compProd ht]
  refine lintegral_congr fun p => ?_
  have hm : Measurable (fun e => f (fill P (p,e))) :=
    hf.comp ((measurable_fill P).comp measurable_prodMk_left)
  rw [Budget.Trial.Magnetic.reading, lintegral_map hm (LayerBridge.Exterior.continuous_read P).measurable]
  have hw : Measurable (fun σ => f (replaceState (p,σ))) := ht.comp measurable_prodMk_left
  have ht' : Measurable (fun σ : Channel.Field => f (fill P (p,LayerBridge.Exterior.read P σ))) :=
    hm.comp (LayerBridge.Exterior.continuous_read P).measurable
  change (∫⁻ σ, f (fill P (p,LayerBridge.Exterior.read P σ)) ∂(Budget.Trial.Magnetic.state β ν X U J D A p).toMeasure) =
    ∫⁻ σ, f (replaceState (p,σ)) ∂(Budget.Trial.Magnetic.state β ν X U J D A p).toMeasure
  rw [Budget.Trial.Magnetic.lintegral_state _ _ _ _ _ _ _ ht',Budget.Trial.Magnetic.lintegral_state _ _ _ _ _ _ _ hw]
  refine lintegral_congr fun η => congrArg (_ * ·) ?_
  refine ho _ _ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  intro i hi
  by_cases h : i ∈ P
  · simp [fill,White.fill,fillRegion,LayerBridge.Exterior.read,replaceState,h]
  have hm := (mem_union.mp hi).resolve_right h
  simp [fill,White.fill,fillRegion,replaceState,h,hm]

theorem expected_kl (hν : ResamplesWindow β U ν) (hj : J ⊆ U) (hp : P ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (h : Disjoint J P) (hq : Q ⊆ U) (ht : Disjoint P Q) :
    (∫⁻ p, ∫⁻ e, klDiv ((Budget.Trial.Magnetic.refined β ν X U J D A p P e).toMeasure.map (LayerBridge.Exterior.read Q))
      ((Budget.Trial.Magnetic.state β ν X U J D A p).toMeasure.map (LayerBridge.Exterior.read Q)) ∂Budget.Trial.Magnetic.reading β ν X U J D A p P
      ∂Magnetic.law ν X A) ≤
    ENNReal.ofReal (cmi (Magnetic.H ν X) (old (truth P)) (labels (White.labels J D) A)
      (old (truth (Q \ J)))) := by
  have hv := hidden_part hq ht J
  let f := fun p => ENNReal.ofReal (priceOf β ν X U J P (Q \ J) D A p)
  have hf : Measurable f := (measurable_priceOf ν X D A hv).ennreal_ofReal
  have ho : On (J ∪ P) D A f := fun p q h₁ h₂ h₃ =>
    congrArg ENNReal.ofReal (priceOf_on ν X hv hd ha p q h₁ h₂ h₃)
  obtain ⟨hi,he⟩ := cmi_price X hν hj hp hv hd ha
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun p => priceOf_nonneg ν X D A p hv)]
  refine le_trans ?_ (integrate_read ν X hν hj hp hd ha hf ho).le
  exact lintegral_mono fun p => lintegral_mono fun e => fiber_kl ν X hd ha h hq ht p e

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics ProbabilityTheory
open Budget.Trial Budget.Trial.Magnetic
open LayerBridge.Exterior (read continuous_read)
open Stress.Fixed.Construction.Posterior.Precision (risk)
open scoped ENNReal

variable {U J P Q : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    (ν : Channel.State) (X : ℝ) {K : Type} [Fintype K]

theorem measurable_angle (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (P : Finset Site) :
    Measurable (fun p => (Budget.Trial.Magnetic.angleLaw β ν X U J D A p P).toMeasure) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable fun p => Budget.Trial.Magnetic.reading β ν X U J D A p P s
  simp only [Budget.Trial.Magnetic.reading, Measure.map_apply (LayerBridge.Exterior.continuous_read P).measurable hs]
  exact (Budget.Trial.Magnetic.stateKernel β ν X U J D A).measurable_coe ((LayerBridge.Exterior.continuous_read P).measurable hs)

variable (β) in
def more (U J P : Finset Site) (D : Finset White.Tag) (A : Finset Tag)
    (Y : K → Channel.Field → ℝ) (u v : K → ℝ) (p : Sample) (t : ℝ) (i : K) :=
  extra (Budget.Trial.Magnetic.state β ν X U J D A p) (Budget.Trial.Magnetic.angleLaw β ν X U J D A p P)
    (Budget.Trial.Magnetic.refined β ν X U J D A p P) Y u v t i

theorem more_nonneg (U J P : Finset Site) (D : Finset White.Tag) (A : Finset Tag)
    (Y : K → Channel.Field → ℝ) (u v : K → ℝ) (p : Sample) (t : ℝ) (i : K) :
    0 ≤ more β ν X U J P D A Y u v p t i :=
  integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

theorem more_risk (J : Finset Site) (hp : P ⊆ U) (D : Finset White.Tag) (A : Finset Tag)
    {Y : K → Channel.Field → ℝ} (hy : ∀ j, Continuous (Y j)) (u v : K → ℝ)
    (p : Sample) (t : ℝ) (i : K) :
    more β ν X U J P D A Y u v p t i =
      Stress.Fixed.Construction.Posterior.Precision.risk (Budget.Trial.Magnetic.state β ν X U J D A p) (curve Y u v t) (Y i) -
        ∫ e, Stress.Fixed.Construction.Posterior.Precision.risk (Budget.Trial.Magnetic.refined β ν X U J D A p P e) (curve Y u v t) (Y i)
          ∂(Budget.Trial.Magnetic.angleLaw β ν X U J D A p P).toMeasure :=
  integral_gain _ _ _ (Budget.Trial.Magnetic.refined_measurable ..)
    (fun j => continuous_const.mul (hy j)) (hy i) (Budget.Trial.Magnetic.mixture ν X D A p hp).symm

theorem measurable_more (J : Finset Site) (hp : P ⊆ U) (D : Finset White.Tag)
    (A : Finset Tag) {Y : K → Channel.Field → ℝ} (hy : ∀ j, Continuous (Y j))
    (u v : K → ℝ) (i : K) :
    Measurable (fun q : ℝ × Sample => more β ν X U J P D A Y u v q.2 q.1 i) := by
  let H := ℝ × Sample
  let E := Pattern 2 P
  let κ : Kernel H E := ⟨fun q => (Budget.Trial.Magnetic.angleLaw β ν X U J D A q.2 P).toMeasure,
    (measurable_angle ..).comp measurable_snd⟩
  have hk : IsMarkovKernel κ := ⟨fun q => (Budget.Trial.Magnetic.angleLaw β ν X U J D A q.2 P).property⟩
  have hr : Measurable fun q : H × E => (Budget.Trial.Magnetic.refined β ν X U J D A q.1.2 P q.2).toMeasure :=
    (Budget.Trial.Magnetic.state_measurable ..).comp ((measurable_fill P).comp
      (measurable_fst.snd.prodMk measurable_snd))
  have hm : Measurable fun q : H => (Budget.Trial.Magnetic.state β ν X U J D A q.2).toMeasure :=
    (Budget.Trial.Magnetic.state_measurable ..).comp measurable_snd
  have hs (j : K) : Measurable fun q : H × Channel.Field => curve Y u v q.1.1 j q.2 :=
    (((continuous_apply j).comp (amplitude_continuous u v)).measurable.comp
      measurable_fst.fst).mul ((hy j).measurable.comp measurable_snd)
  have ht (j : K) :
      Measurable fun q : (H × E) × Channel.Field => curve Y u v q.1.1.1 j q.2 :=
    (hs j).comp (measurable_fst.fst.prodMk measurable_snd)
  have hg := measurable_risk _ hm (W := fun q => curve Y u v q.1) hs (hy i).measurable
  have hu := measurable_risk _ hr (W := fun q => curve Y u v q.1.1) ht (hy i).measurable
  simp_rw [more_risk ν X J hp D A hy]
  exact hg.sub (hu.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher
end
