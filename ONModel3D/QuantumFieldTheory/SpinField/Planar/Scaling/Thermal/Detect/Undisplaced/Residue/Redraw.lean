module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Local.Redraw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Local.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Record.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Local.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Sides
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Conditional

/-! The law of one side after the other side is drawn again. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Pulse

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

open LayerBridge.Surface

variable (c : Site) (L : ℕ) {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u))
    (v : Site) (J : Finset Site)

variable (β) in
def redraw (Λ : Finset Site) : Kernel (Raw I) (SpinConfiguration 2) where
  toFun p := (Posterior.conditioned β S hS p.2 Λ p.1).toMeasure
  measurable' := by
    have hm := measurable_image (P := fun p : Raw I => updateLaw β Λ p.1)
      ((specification 2 β Λ).comap Prod.fst measurable_fst)
      (fun _ => rfl) hS measurable_snd (F := fun _ => id) measurable_snd
    simp only [image,Measure.map_id] at hm
    exact hm

instance redraw_markov (Λ : Finset Site) : IsMarkovKernel (redraw β S hS Λ) :=
  ⟨fun p => (Posterior.conditioned β S hS p.2 Λ p.1).property⟩

theorem redraw_integral {Λ : Finset Site} {ν : Grid.Law} (hu : Updates β Λ ν)
    {F : Raw I → ℝ} (hF : Measurable F) (hb : ∀ p, |F p| ≤ 1) :
    (∫ p, ∫ τ, F (τ,output S p) ∂(Posterior.conditioned β S hS (output S p) Λ p.1).toMeasure
        ∂ν.toMeasure.prod (Grid.noise I)) =
    ∫ p, F (p.1,output S p) ∂ν.toMeasure.prod (Grid.noise I) := by
  let G (p : Raw I) := ∫ τ, F (τ,p.2) ∂redraw β S hS Λ p
  have hg : Measurable G := by
    have hm : Measurable fun p : Raw I × SpinConfiguration 2 => F (p.2,p.1.2) :=
      hF.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := redraw β S hS Λ)).measurable

  have test (y : I × Fin 2 → ℝ) : Gap.Report.Test (fun σ => F (σ,y)) 1 :=
    ⟨hF.comp measurable_prodMk_right,fun _ => hb _⟩
  have hbg (p : Raw I) : |G p| ≤ 1 := (test p.2).mean (Posterior.conditioned β S hS p.2 Λ p.1)
  have hi (f : Raw I → ℝ) (hf : Measurable f) (hf' : ∀ p, |f p| ≤ 1) :
      Integrable (fun p => f (p.1,output S p)) (ν.toMeasure.prod (Grid.noise I)) :=
    .of_bound (hf.comp (measurable_fst.prodMk (measurable_output hS))).aestronglyMeasurable
      1 (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hf' _)
  refine (integral_sample (ν := ν) hS hg (hi G hg hbg)).2.symm.trans
    (Eq.trans ?_ (integral_sample (ν := ν) hS hF (hi F hF hb)).2)
  refine integral_congr_ae (.of_forall fun p => ?_)
  rw [Posterior.sample,Posterior.sample,posterior_eq_integral ν hS,posterior_eq_integral ν hS]
  exact Posterior.conditioned.updates S hS (output S p) hu (test _)

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

open LayerBridge.Surface
open StatisticalMechanics.PhaseDiagram.XY.Current (project_kernel)

variable (c : Site) (L : ℕ) {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u))
    (v : Site) (J : Finset Site)

theorem free_updates : Updates β (Block.ball c L v 3 \ Block.region c L J)
    (Block.law β (Block.center c L v) (5 * Block.width L)) := by
  apply Gap.Report.free_updates
  let D := Block.ball c L v 3 \ Block.region c L J
  let z := Block.center c L v
  have hb (x : Site) (hx : x ∈ D) :
      ‖x - z‖ ≤ ((3 * Block.width L + L : ℕ) : ℝ) :=
    (Block.mem_move_box ..).mp (Finset.mem_sdiff.mp hx).1

  intro x hx
  apply (Block.mem_move_box ..).mpr
  have hs : 3 * Block.width L + L + 1 ≤ 4 * (5 * Block.width L) := by
    unfold Block.width
    omega
  apply le_trans _ (Nat.cast_le.mpr hs)
  rw [Nat.cast_add, Nat.cast_one]
  by_cases hi : x ∈ D
  · exact (hb x hi).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨y,hy,hd⟩ := Block.neighbor_dist hx hi
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub x y z).trans (add_le_add hd (hb y hy))

private theorem integral_ring
    (f : ((Pulse.Record c L J I × Rim c L v) × Core c L v) → ℝ) (hf : Measurable f)
    (p : Raw I) :
    (∫ q, f (known c L S v J p,q) ∂Block.ringLaw β c L S hS v J p) =
    ∫ τ, f (view c L v J (τ,output S p)) ∂(Block.pinned β c L S hS (output S p) v J p.1).toMeasure := by
  let D := Block.ball c L v 3 \ Block.region c L J
  change (∫ q, f (known c L S v J p,q)
    ∂(Block.pinned β c L S hS (output S p) v J p.1).toMeasure.map
      (LayerBridge.Exterior.read (Block.tile c L v))) = _
  rw [integral_map_of_stronglyMeasurable (f := fun q => f (known c L S v J p,q))
    (LayerBridge.Exterior.continuous_read _).measurable
    (hf.comp measurable_prodMk_left).stronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [Posterior.conditioned.fixed S hS (output S p) D p.1] with τ hτ

  have h₁ : LayerBridge.Exterior.read (Block.region c L J) τ = LayerBridge.Exterior.read (Block.region c L J) p.1 :=
    funext fun i => hτ i fun hi => (Finset.mem_sdiff.mp hi).2 i.property
  have h₂ : LayerBridge.Exterior.read (Block.ring c L v) τ = LayerBridge.Exterior.read (Block.ring c L v) p.1 :=
    funext fun i => hτ i fun hi => (Finset.mem_sdiff.mp i.property).2 (Finset.mem_sdiff.mp hi).1
  simp only [known,view,h₁,h₂]

theorem integral_law (hlocal : ∀ u, Block.Local L (S u)) (hj : J ∈ Block.pinsets v)
    {f : ((Pulse.Record c L J I × Rim c L v) × Core c L v) → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    (∫ x, f x ∂law β c L S hS v J) =
      ∫ p, f (Pulse.observe c L S v J p) ∂Block.dataLaw β c L v I := by
  have hm := (measurable_known c L S hS v J).prodMap (measurable_id (α := Core c L v))
  rw [law, ← PhaseDiagram.XY.Current.project_kernel _ _ (measurable_known c L S hS v J),comap_ring _ _ _ _ _ _ hlocal hj,
    integral_map_of_stronglyMeasurable hm hf.stronglyMeasurable,
    Measure.integral_compProd (f := fun x => f (Prod.map (known c L S v J) id x))
      (.of_bound (hf.comp hm).aestronglyMeasurable 1
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb _))]

  refine Eq.trans (integral_congr_ae (.of_forall (integral_ring c L S hS v J f hf))) ?_
  exact redraw_integral S hS (free_updates c L v J) (F := f ∘ view c L v J)
    (hf.comp (measurable_view c L v J)) (fun _ => hb _)

theorem law_eq (hlocal : ∀ u, Block.Local L (S u)) (hj : J ∈ Block.pinsets v) :
    law β c L S hS v J = (Block.dataLaw β c L v I).map (Pulse.observe c L S v J) := by
  have hm := measurable_observe c L S hS v J
  have : IsProbabilityMeasure (law β c L S hS v J) := by
    have := (Measure.isProbabilityMeasure_map_iff
      (μ := Block.dataLaw β c L v I) (measurable_known c L S hS v J).aemeasurable).mpr inferInstance
    unfold law
    infer_instance
  refine Measure.ext fun s hs => ?_
  have hf : Measurable (s.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hs
  rw [Measure.map_apply hm hs,← ofReal_measureReal (measure_ne_top _ s),
    ← ofReal_measureReal (measure_ne_top _ (Pulse.observe c L S v J ⁻¹' s)),
    ← integral_indicator_one hs, ← integral_indicator_one (hm hs)]
  apply congrArg ENNReal.ofReal
  refine (integral_law c L S hS v J hlocal hj hf (fun _ => ?_)).trans rfl
  simp only [Set.indicator]
  split <;> simp

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse
end
