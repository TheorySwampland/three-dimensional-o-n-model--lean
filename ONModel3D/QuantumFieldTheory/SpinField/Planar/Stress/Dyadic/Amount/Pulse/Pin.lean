module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.True
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Merge

/-! Disintegrate a noisy experiment after true pins and randomize the reports without changing the hidden signal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

section

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

open Posterior.Precision

section
variable {E Ω Y W K : Type} [MeasurableSpace E] [MeasurableSpace Ω]
    [MeasurableSpace Y] [MeasurableSpace W] [Fintype K]
    [StandardBorelSpace Ω] [Nonempty Ω]

theorem pin (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure W) [IsProbabilityMeasure ν]
    {s : Ω → E} (hs : Measurable s) :
    (μ.prod ν).map (fun p => (s p.1,p)) =
      μ.map s ⊗ₘ (condDistrib id s μ ×ₖ Kernel.const E ν) := by
  have he : (Kernel.const E ν).comap (Prod.fst : E × Ω → E) measurable_fst =
      Kernel.const (E × Ω) ν := by
    exact Kernel.ext fun _ => rfl
  rw [← product_kernel,← Measure.compProd_assoc', compProd_map_condDistrib
    hs.aemeasurable measurable_id.aemeasurable,he,Measure.compProd_const]
  have ht := Measure.map_prod_map μ ν (hs.prodMk measurable_id) measurable_id
  rw [Measure.map_id] at ht
  rw [ht, Measure.map_map (by fun_prop) ((hs.prodMk measurable_id).prodMap measurable_id)]
  rfl

theorem integral_pin (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure W)
    [IsProbabilityMeasure ν] {s : Ω → E} (hs : Measurable s)
    {F : E × (Ω × W) → ℝ} (hf : Measurable F) (hb : ∀ p, |F p| ≤ 1) :
    (∫ p, F (s p.1,p) ∂μ.prod ν) =
      ∫ e, ∫ p, F (e,p) ∂(condDistrib id s μ e).prod ν ∂μ.map s := by
  have hm : Measurable (fun p : Ω × W => (s p.1,p)) :=
    (hs.comp measurable_fst).prodMk measurable_id
  rw [← integral_map_of_stronglyMeasurable hm hf.stronglyMeasurable, pin μ ν hs,
    Measure.integral_compProd (.of_bound hf.aestronglyMeasurable 1
      (.of_forall fun _ => (Real.norm_eq_abs _).trans_le (hb _)))]
  simp only [Kernel.prod_apply,Kernel.const_apply]

theorem bounded_ext {P Q : Measure Y} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ F : Y → ℝ, Measurable F → (∀ p, |F p| ≤ 1) →
      (∫ p, F p ∂P) = ∫ p, F p ∂Q) : P = Q := by
  refine Measure.ext fun s hs => ?_
  rw [← ofReal_measureReal (measure_ne_top P s), ← ofReal_measureReal (measure_ne_top Q s),
    ← integral_indicator_one hs, ← integral_indicator_one hs]
  exact congrArg ENNReal.ofReal (h _ (measurable_one.indicator hs)
    (fun _ => by simp only [Set.indicator]; split <;> simp))

theorem posterior_pin (μ : ProbabilityMeasure Ω) {s : Ω → E} (hs : Measurable s)
    {X : Ω → Y} (hX : Measurable X) {g : K → Ω → ℝ} (hg : ∀ i, Measurable (g i))
    (k : Kernel (E × (K → ℝ)) Y) [IsMarkovKernel k]
    (hk : ∀ e y, k (e,y) =
      (Heat.post (condDistrib id s μ.toMeasure e) (Precision.signal g) 1 y).map X) :
    (μ.toMeasure.prod (Heat.noise K)).map (fun p => ((s p.1,Precision.report g p),X p.1)) =
      (μ.toMeasure.prod (Heat.noise K)).map (fun p => (s p.1,Precision.report g p)) ⊗ₘ k := by
  refine bounded_ext fun F hf hb => ?_
  let H (q : E × (K → ℝ)) := ∫ y, F (q,y) ∂k q
  have hh : Measurable H :=
    (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := k)).measurable
  have hH (q : E × (K → ℝ)) : |H q| ≤ 1 := by
    refine (abs_integral_le_integral_abs ..).trans ?_
    exact (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const _)
      (.of_forall fun _ => hb _)).trans_eq (by simp)

  have hr := measurable_report hg
  have hz : Measurable (fun p : Precision.Sample Ω K => (s p.1,Precision.report g p)) :=
    (hs.comp measurable_fst).prodMk hr
  have hzz : Measurable (fun p : Sample Ω K => ((s p.1,Precision.report g p),X p.1)) :=
    hz.prodMk (hX.comp measurable_fst)
  rw [integral_map_of_stronglyMeasurable hzz hf.stronglyMeasurable,
    Measure.integral_compProd (.of_bound hf.aestronglyMeasurable 1
      (.of_forall fun _ => (Real.norm_eq_abs _).trans_le (hb _)))]
  refine Eq.trans ?_ (integral_map_of_stronglyMeasurable hz hh.stronglyMeasurable).symm
  refine (integral_pin μ.toMeasure (Heat.noise K) hs
    (F := fun p => F ((p.1,Precision.report g p.2),X p.2.1))
    (hf.comp ((measurable_fst.prodMk (hr.comp measurable_snd)).prodMk
      (hX.comp measurable_snd.fst))) (fun _ => hb _)).trans ?_
  refine Eq.trans ?_ (integral_pin μ.toMeasure (Heat.noise K) hs
    (F := fun p => H (p.1,Precision.report g p.2))
    (hh.comp (measurable_fst.prodMk (hr.comp measurable_snd))) (fun _ => hH _)).symm
  refine integral_congr_ae (.of_forall fun e => ?_)
  let P : ProbabilityMeasure Ω := ⟨condDistrib id s μ.toMeasure e,inferInstance⟩
  let f (p : Sample Ω K) := F ((e,p.2),X p.1)
  have hF : Measurable f :=
    hf.comp ((measurable_const.prodMk measurable_snd).prodMk (hX.comp measurable_fst))

  refine (Precision.exchange (μ := P) hg hF (Integrable.of_bound
    (hF.comp (measurable_fst.prodMk hr)).aestronglyMeasurable 1
      (.of_forall fun _ => (Real.norm_eq_abs _).trans_le (hb _)))).trans ?_
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only [H]
  rw [hk]
  exact (integral_map_of_stronglyMeasurable hX
    (hf.comp (measurable_prodMk_left (x := (e,Precision.report g p)))).stronglyMeasurable).symm

end

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable (c : Site) (L : ℕ) {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u))
    (v : Site) (J : Finset Site)

theorem base_joint :
    (Block.dataLaw c L v I).map (Prod.map Prod.fst id ∘ observe c L S v J) =
      (Block.dataLaw c L v I).map (Prod.fst ∘ known c L S v J) ⊗ₘ base c L S hS v J := by
  have ht := posterior_pin (Block.law (Block.center c L v) (5 * Block.width L))
    (continuous_read (Block.region c L J)).measurable
    (continuous_read (Block.tile c L v)).measurable hS (base c L S hS v J)
    (fun e y => base_apply c L S hS v J (e,y))
  have he : Precision.report S = output S := funext fun p => funext fun i => report_apply S p i
  rw [he] at ht
  exact ht

theorem information_eq (hlocal : ∀ u, Block.Local L (S u)) (hj : J ∈ Block.pinsets v) :
    Block.information c L S hS v J =
      trueInfo (Block.law (Block.center c L v) (5 * Block.width L)) (Block.region c L J)
        (Block.tile c L v) (Block.ring c L v) S := by
  rw [compressed c L S hS v J hlocal hj,law_eq c L S hS v J hlocal hj]
  symm
  apply excess_eq
  rw [Measure.map_map (measurable_fst.prodMap measurable_id)
    (measurable_capture _ _ _ hS),Measure.fst,
    Measure.map_map measurable_fst (measurable_capture _ _ _ hS),
    Measure.map_map measurable_fst (measurable_fst.comp (measurable_capture _ _ _ hS))]
  exact base_joint c L S hS v J

end

section

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

abbrev Noise (I : Type) := I × Fin 2 → ℝ

variable {I K W : Type} [Fintype I] [Fintype K] [MeasurableSpace W]

theorem prod_map_id {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure X) (ν : Measure W) [IsFiniteMeasure ν] {c : X → Y} (hc : Measurable c) :
    (ρ.map c).prod ν = (ρ.prod ν).map (Prod.map c id) := by
  have he := Measure.map_prod_map ρ ν hc measurable_id
  rwa [Measure.map_id] at he

theorem randomize (μ : Grid.Law) (S U V : Finset Site)
    {A : I × Fin 2 → Observable} {B : K × Fin 2 → Observable}
    (hA : ∀ i, Measurable (A i)) (hB : ∀ i, Measurable (B i))
    (ν : Measure W) [IsProbabilityMeasure ν] {f : Noise I × W → Noise K}
    {g : Noise K → Noise I}
    (hf : MeasurePreserving f ((Grid.noise I).prod ν) (Grid.noise K))
    (hg : Measurable g) (hr : ∀ p, g (f p) = p.1)
    (he : ∀ (σ : SpinConfiguration 2) (p : Noise I × W),
      f (output A (σ,p.1),p.2) = output B (σ,f p)) :
    trueInfo μ S U V B ≤ trueInfo μ S U V A := by

  have : StandardBorelSpace (Noise K) := by
    have : Countable (K × Fin 2) := inferInstance
    exact StandardBorelSpace.pi_countable
  have : StandardBorelSpace (Pattern 2 S × Noise K) := StandardBorelSpace.prod
  have : StandardBorelSpace ((Pattern 2 S × Noise K) × Pattern 2 V) := StandardBorelSpace.prod
  let H := ((Pattern 2 S × Noise I) × Pattern 2 V)
  let F (p : H × W) := ((p.1.1.1,f (p.1.1.2,p.2)),p.1.2)
  let G (w : Pattern 2 S × Noise K) := (w.1,g w.2)
  have hF : Measurable F := (measurable_fst.fst.fst.prodMk
    (hf.measurable.comp (measurable_fst.fst.snd.prodMk measurable_snd))).prodMk
      measurable_fst.snd
  have hG : Measurable G := measurable_fst.prodMk (hg.comp measurable_snd)
  have hrec (p : H × W) : G (F p).1 = p.1.1 := by simp only [F,G,hr]
  have hs := process_le ν measurable_fst measurable_fst hF hG hrec
    ((μ.toMeasure.prod (Grid.noise I)).map (capture S U V A))
  refine (excess_congr measurable_fst ?_).trans_le hs
  have hp := ((MeasurePreserving.id μ.toMeasure).prod hf).comp
    (measurePreserving_prodAssoc μ.toMeasure (Grid.noise I) ν)
  rw [← hp.map_eq, Measure.map_map (measurable_capture S U V hB) hp.measurable,
    prod_map_id _ _ (measurable_capture S U V hA),
    Measure.map_map (measurable_process hF) ((measurable_capture S U V hA).prodMap measurable_id)]
  refine congrArg (fun h => Measure.map h ((μ.toMeasure.prod (Grid.noise I)).prod ν)) ?_
  funext p
  change (((read S p.1.1,output B (p.1.1,f (p.1.2,p.2))),read V p.1.1),read U p.1.1) =
    (((read S p.1.1,f (output A p.1,p.2)),read V p.1.1),read U p.1.1)
  exact congrArg (fun y => (((read S p.1.1,y),read V p.1.1),read U p.1.1))
    (he p.1.1 (p.1.2,p.2)).symm

end

section

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

def pointReading {K : Type} (A : K → Site) (b : K → ℝ)
    (i : K × Fin 2) : Observable := fun σ => b i.1 * (σ (A i.1)).val i.2

theorem continuous_pointReading {K : Type} (A : K → Site) (b : K → ℝ)
    (i : K × Fin 2) : Continuous (pointReading A b i) := by
  unfold pointReading
  fun_prop

theorem info_merge {K : Type} [Fintype K] (A : K → Site) (b : K → ℝ)
    (D : Finset Site) (d : ↥D → ℝ) (hA : ∀ k, A k ∈ D)
    (hd : ∀ i, 0 < d i)
    (he : ∀ i, d i ^ 2 = ∑ k ∈ Finset.univ.filter (fun k => A k = i.val), b k ^ 2)
    (μ : Grid.Law) (S U V : Finset Site) :
    trueInfo μ S U V (pointReading A b) ≤
      trueInfo μ S U V (pointReading (fun i : ↥D => i.val) d) := by
  obtain ⟨f,g,hf,hg,hr,ht⟩ := merge A b D d hA hd he
  refine randomize μ S U V (fun i => (continuous_pointReading _ _ i).measurable)
    (fun i => (continuous_pointReading _ _ i).measurable) (Grid.noise K) hf hg hr ?_
  intro σ p
  exact ht (fun x j => (σ x).val j) p

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
