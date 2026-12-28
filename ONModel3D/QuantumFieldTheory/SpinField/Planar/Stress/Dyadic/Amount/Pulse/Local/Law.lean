module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Local.Redraw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Update

/-! The compressed experiment has the true joint law of the center, ring and public reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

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

def view (p : Raw I) : (Record c L J I × Rim c L v) × Core c L v :=
  (((read (Block.region c L J) p.1, p.2),read (Block.ring c L v) p.1),
    read (Block.tile c L v) p.1)

def observe (p : Raw I) : (Record c L J I × Rim c L v) × Core c L v :=
  (known c L S v J p,read (Block.tile c L v) p.1)

omit [Fintype I] in
theorem measurable_view : Measurable (view (I := I) c L v J) :=
  ((((continuous_read _).measurable.comp measurable_fst).prodMk measurable_snd).prodMk
    ((continuous_read _).measurable.comp measurable_fst)).prodMk
      ((continuous_read _).measurable.comp measurable_fst)

include hS in
omit [Fintype I] in
theorem measurable_observe : Measurable (observe c L S v J) :=
  (measurable_known c L S hS v J).prodMk ((continuous_read _).measurable.comp measurable_fst)

theorem free_updates : Updates betaChi (Block.ball c L v 3 \ Block.region c L J)
    (Block.law (Block.center c L v) (5 * Block.width L)) := by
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
    (f : ((Record c L J I × Rim c L v) × Core c L v) → ℝ) (hf : Measurable f)
    (p : Raw I) :
    (∫ q, f (known c L S v J p,q) ∂Block.ringLaw c L S hS v J p) =
    ∫ τ, f (view c L v J (τ,output S p)) ∂(Block.pinned c L S hS (output S p) v J p.1).toMeasure := by
  let D := Block.ball c L v 3 \ Block.region c L J
  change (∫ q, f (known c L S v J p,q)
    ∂(Block.pinned c L S hS (output S p) v J p.1).toMeasure.map
      (read (Block.tile c L v))) = _
  rw [integral_map_of_stronglyMeasurable (f := fun q => f (known c L S v J p,q))
    (continuous_read _).measurable
    (hf.comp measurable_prodMk_left).stronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [conditioned.fixed S hS (output S p) D p.1] with τ hτ

  have h₁ : read (Block.region c L J) τ = read (Block.region c L J) p.1 :=
    funext fun i => hτ i fun hi => (Finset.mem_sdiff.mp hi).2 i.property
  have h₂ : read (Block.ring c L v) τ = read (Block.ring c L v) p.1 :=
    funext fun i => hτ i fun hi => (Finset.mem_sdiff.mp i.property).2 (Finset.mem_sdiff.mp hi).1
  simp only [known,view,h₁,h₂]

theorem integral_law (hlocal : ∀ u, Block.Local L (S u)) (hj : J ∈ Block.pinsets v)
    {f : ((Record c L J I × Rim c L v) × Core c L v) → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    (∫ x, f x ∂law c L S hS v J) =
      ∫ p, f (observe c L S v J p) ∂Block.dataLaw c L v I := by
  have hm := (measurable_known c L S hS v J).prodMap (measurable_id (α := Core c L v))
  rw [law, ← project_kernel _ _ (measurable_known c L S hS v J),comap_ring _ _ _ _ _ _ hlocal hj,
    integral_map_of_stronglyMeasurable hm hf.stronglyMeasurable,
    Measure.integral_compProd (f := fun x => f (Prod.map (known c L S v J) id x))
      (.of_bound (hf.comp hm).aestronglyMeasurable 1
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb _))]

  refine Eq.trans (integral_congr_ae (.of_forall (integral_ring c L S hS v J f hf))) ?_
  exact redraw_integral S hS (free_updates c L v J) (F := f ∘ view c L v J)
    (hf.comp (measurable_view c L v J)) (fun _ => hb _)

theorem law_eq (hlocal : ∀ u, Block.Local L (S u)) (hj : J ∈ Block.pinsets v) :
    law c L S hS v J = (Block.dataLaw c L v I).map (observe c L S v J) := by
  have hm := measurable_observe c L S hS v J
  have : IsProbabilityMeasure (law c L S hS v J) := by
    have := (Measure.isProbabilityMeasure_map_iff
      (μ := Block.dataLaw c L v I) (measurable_known c L S hS v J).aemeasurable).mpr inferInstance
    unfold law
    infer_instance
  refine Measure.ext fun s hs => ?_
  have hf : Measurable (s.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hs
  rw [Measure.map_apply hm hs,← ofReal_measureReal (measure_ne_top _ s),
    ← ofReal_measureReal (measure_ne_top _ (observe c L S v J ⁻¹' s)),
    ← integral_indicator_one hs, ← integral_indicator_one (hm hs)]
  apply congrArg ENNReal.ofReal
  refine (integral_law c L S hS v J hlocal hj hf (fun _ => ?_)).trans rfl
  simp only [Set.indicator]
  split <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
