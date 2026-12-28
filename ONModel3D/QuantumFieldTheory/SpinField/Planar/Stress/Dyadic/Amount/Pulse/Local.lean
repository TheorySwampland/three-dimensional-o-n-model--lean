module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Information

/-! Retain precisely the pinned spins, reported signal and outer ring of a local experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

abbrev Raw (I : Type) := SpinConfiguration 2 × (I × Fin 2 → ℝ)
abbrev Record (c : Site) (L : ℕ) (J : Finset Site) (I : Type) :=
  Pattern 2 (Block.region c L J) × (I × Fin 2 → ℝ)
abbrev Rim (c : Site) (L : ℕ) (v : Site) := Pattern 2 (Block.ring c L v)
abbrev Core (c : Site) (L : ℕ) (v : Site) := Pattern 2 (Block.tile c L v)

variable (c : Site) (L : ℕ) {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u))
    (v : Site) (J : Finset Site)

def known (p : Raw I) : Record c L J I × Rim c L v :=
  ((read (Block.region c L J) p.1, output S p), read (Block.ring c L v) p.1)

include hS in
omit [Fintype I] in
theorem measurable_known : Measurable (known c L S v J) :=
  (((continuous_read _).measurable.comp measurable_fst).prodMk
    (measurable_output hS)).prodMk ((continuous_read _).measurable.comp measurable_fst)

def repackage (σ : SpinConfiguration 2) (y : I × Fin 2 → ℝ) : Raw I :=
  (σ, fun i => y i - S i σ)

omit [Fintype I] in
theorem output_repackage (σ : SpinConfiguration 2) (y : I × Fin 2 → ℝ) :
    output S (repackage S σ y) = y := by
  funext i
  exact add_sub_cancel _ _

include hS in
omit [Fintype I] in
theorem measurable_repackage {X : Type} [MeasurableSpace X]
    {σ : X → SpinConfiguration 2} {y : X → I × Fin 2 → ℝ}
    (hσ : Measurable σ) (hy : Measurable y) :
    Measurable fun x => repackage S (σ x) (y x) := by
  exact hσ.prodMk (Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp hy).sub ((hS i).comp hσ))

def restore (z : Record c L J I) : SpinConfiguration 2 :=
  fillRegion (Block.region c L J) (exterior 0) z.1

def restoreRim (z : Record c L J I × Rim c L v) : SpinConfiguration 2 :=
  fillRegion (Block.ring c L v) (restore c L J z.1) z.2

omit [Fintype I] in
theorem measurable_restore : Measurable (restore (I := I) c L J) :=
  (continuous_fill _ _).measurable.comp measurable_fst

omit [Fintype I] in
theorem measurable_restoreRim : Measurable (restoreRim (I := I) c L v J) :=
  (continuous_fillRegion _).measurable.comp
    (((measurable_restore c L J).comp measurable_fst).prodMk measurable_snd)

def ring : Kernel (Record c L J I × Rim c L v) (Core c L v) :=
  (Block.ringLaw c L S hS v J).comap
    (fun z => repackage S (restoreRim c L v J z) z.1.2)
    (measurable_repackage S hS (measurable_restoreRim c L v J)
      (measurable_snd.comp measurable_fst))

instance ring_markov : IsMarkovKernel (ring c L S hS v J) := by
  unfold ring
  infer_instance

def base : Kernel (Record c L J I) (Core c L v) :=
  (Block.freeLaw c L S hS v J).comap
    (fun z => repackage S (restore c L J z) z.2)
    (measurable_repackage S hS (measurable_restore c L J) measurable_snd)

instance base_markov : IsMarkovKernel (base c L S hS v J) := by
  unfold base
  infer_instance

theorem ring_apply (z : Record c L J I × Rim c L v) :
    ring c L S hS v J z =
      (Block.pinned c L S hS z.1.2 v J (restoreRim c L v J z)).toMeasure.map
        (read (Block.tile c L v)) := by
  change (Block.pinned c L S hS (output S (repackage S (restoreRim c L v J z) z.1.2))
    v J (restoreRim c L v J z)).toMeasure.map _ = _
  rw [output_repackage]

theorem base_apply (z : Record c L J I) :
    base c L S hS v J z =
      (Heat.post (Block.baseline c L v J z.1) (table S) 1 z.2).map
        (read (Block.tile c L v)) := by
  change (Block.reference c L S hS (output S (repackage S (restore c L J z) z.2))
    v J (restore c L J z)).toMeasure.map _ = _
  have e : read (Block.region c L J) (restore c L J z) = z.1 := by
    funext i
    simp only [LayerBridge.Exterior.read,restore,fillRegion,dite_eq_left i.property]
  simp only [output_repackage,Block.reference,Block.referencePrior,e]
  rfl

theorem comap_ring (hlocal : ∀ u, Block.Local L (S u)) (hj : J ∈ Block.pinsets v) :
    (ring c L S hS v J).comap (known c L S v J) (measurable_known c L S hS v J) =
      Block.ringLaw c L S hS v J := by
  apply Kernel.ext
  intro p
  rw [Kernel.comap_apply, ring_apply]
  refine Block.pinned_depends (c := c) S hS (output S p) hlocal hj ?_
  intro x hx
  by_cases h : x ∈ Block.ring c L v
  · simp only [known, restoreRim, fillRegion, dite_eq_left h, LayerBridge.Exterior.read]
  have hm := (Finset.mem_union.mp hx).resolve_right h
  simp only [known,restoreRim,fillRegion,dite_eq_right h,restore,dite_eq_left hm,LayerBridge.Exterior.read]

theorem comap_base :
    ((base c L S hS v J).comap Prod.fst measurable_fst).comap
      (known c L S v J) (measurable_known c L S hS v J) =
      Block.freeLaw c L S hS v J := by
  apply Kernel.ext
  intro p
  rw [Kernel.comap_apply,Kernel.comap_apply,base_apply]
  rfl

def law : Measure ((Record c L J I × Rim c L v) × Core c L v) :=
  (Block.dataLaw c L v I).map (known c L S v J) ⊗ₘ ring c L S hS v J

theorem compressed (hlocal : ∀ u, Block.Local L (S u)) (hj : J ∈ Block.pinsets v) :
    Block.information c L S hS v J =
      localKL (law c L S hS v J) ((base c L S hS v J).comap Prod.fst measurable_fst) := by
  rw [Block.information,← comap_ring c L S hS v J hlocal hj,← comap_base,
    pullback,localKL,law,Measure.fst_compProd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
