module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Update
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Region
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! # The Gibbs update after pinning exterior spins -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Far

open MeasureTheory Filter ProbabilityTheory
open Critical NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

open scoped ProbabilityTheory ENNReal
open Critical.Interaction

local instance spinPinsNonempty : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable {μ : Grid.Law} {Λ S U : Finset Site}

/-- A finite free law fixes every strictly interior Gibbs update. -/
theorem invariant (hi : neighborhood U ⊆ Λ) :
    specification 2 betaChi U ∘ₘ (law Λ).toMeasure = (law Λ).toMeasure :=
  LayerBridge.Surface.updates_iff.mpr (integral_resample_of_interior betaChi hi 0 (exterior 0))

theorem read_fill (hd : Disjoint S U) (σ : SpinConfiguration 2) (η : Pattern 2 U) :
    read S (fillRegion U σ η) = read S σ := by
  funext i
  exact dite_eq_right (Finset.disjoint_left.mp hd i.property)

private theorem update_event (hd : Disjoint S U)
    (A : Set (Pattern 2 S × SpinConfiguration 2)) (ha : MeasurableSet A)
    (σ : SpinConfiguration 2) :
    specification 2 betaChi U σ ((fun τ => (read S τ,τ)) ⁻¹' A) =
      specification 2 betaChi U σ (Prod.mk (read S σ) ⁻¹' A) := by
  have hm : Measurable (fun τ : SpinConfiguration 2 => (read S τ,τ)) :=
    (continuous_read S).measurable.prodMk measurable_id
  change (updateLaw betaChi U σ).toMeasure _ = (updateLaw betaChi U σ).toMeasure _
  rw [updateLaw,volumeLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (continuous_fill U σ).measurable (hm ha),
    Measure.map_apply (continuous_fill U σ).measurable (measurable_prodMk_left ha)]
  congr 1
  ext η
  simp only [Set.mem_preimage,read_fill hd]


private theorem joint (hi : specification 2 betaChi U ∘ₘ μ.toMeasure = μ.toMeasure)
    (hd : Disjoint S U) :
    μ.toMeasure.map (fun σ => (read S σ,id σ)) = μ.toMeasure.map (read S) ⊗ₘ
      (specification 2 betaChi U ∘ₖ condDistrib id (read S) μ.toMeasure) := by
  let κ := specification 2 betaChi U
  have hm := (continuous_read (N := 2) S).measurable
  ext A ha
  let f : Pattern 2 S × SpinConfiguration 2 → ℝ≥0∞ :=
    fun p => κ p.2 (Prod.mk p.1 ⁻¹' A)
  have hf : Measurable f := by
    let k := Kernel.prodMkLeft (Pattern 2 S) κ
    exact Kernel.measurable_kernel_prodMk_left (κ := k)
      ((measurable_fst.fst.prodMk measurable_snd) ha)
  rw [Measure.compProd_apply ha]
  simp_rw [Kernel.comp_apply' _ _ _ (measurable_prodMk_left ha)]
  change _ = ∫⁻ e, ∫⁻ σ, f (e,σ) ∂condDistrib id (read S) μ.toMeasure e ∂μ.toMeasure.map (read S)
  rw [← Measure.lintegral_compProd hf, compProd_map_condDistrib hm.aemeasurable
    measurable_id.aemeasurable, lintegral_map hf (hm.prodMk measurable_id),
    Measure.map_apply (hm.prodMk measurable_id) ha]
  conv_lhs => rw [← hi]
  rw [Measure.bind_apply ((hm.prodMk measurable_id) ha) (Kernel.aemeasurable _)]
  exact lintegral_congr fun σ => update_event hd A ha σ

/-- Conditional on the exterior readout, the same update still preserves
the prior. This holds simultaneously for every bounded test. -/
theorem pin_invariant (hi : neighborhood U ⊆ Λ) (hd : Disjoint S U) :
    ∀ᵐ e ∂(law Λ).toMeasure.map (read S),
      specification 2 betaChi U ∘ₘ (prior (law Λ) S e).toMeasure =
        (prior (law Λ) S e).toMeasure := by
  have h := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (continuous_read (N := 2) S).measurable measurable_id (joint (invariant hi) hd)
  filter_upwards [h] with e he
  exact he.symm

theorem interior {x : Site} {r : ℕ} (hr : 1 ≤ r) (hl : move x (box (5*r)) ⊆ Λ) :
    neighborhood (move x (box (r-1))) ⊆ Λ :=
  (XY.Current.Packing.neighborhood_move_subset x _).trans
    ((Finset.map_subset_map.mpr ((Activation.neighborhood_box _).trans
      (Cut.box_subset (show r - 1 + 1 ≤ 5*r by omega)))).trans hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Far
end
