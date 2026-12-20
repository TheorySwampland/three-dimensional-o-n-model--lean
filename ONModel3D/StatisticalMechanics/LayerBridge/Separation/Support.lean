module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Support

/-! Repeating an endpoint in the density comparisons of os/vector/bridge.md,
lines 61 and 97–118. Only the last variable varies. Its graph point lies
almost surely in every closed set of full graph measure. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → ℝ}

private theorem graph_point (m : Measure X) (hf : Measurable f) :
    ∀ᵐ x ∂m, ∀ s : Set (X × ℝ), IsClosed s →
      (∀ᵐ y ∂m, (y, f y) ∈ s) → (x, f x) ∈ s := by
  let g : X → X × ℝ := fun x => (x, f x)
  have hg : AEMeasurable g m := (measurable_id.prodMk hf).aemeasurable
  have ha : ∀ᵐ x ∂m, g x ∈ (m.map g).support :=
    mem_ae_of_mem_ae_map hg Measure.support_mem_ae
  filter_upwards [ha] with x hx
  intro s hs he
  exact Measure.support_subset_of_isClosed hs
    ((mem_ae_map_iff hg hs.measurableSet).mpr he) hx

variable {m : Measure X} [SFinite m] {E : ℝ}

theorem pair_diagonal (hf : Measurable f) {P : X × X → ℝ} (hP : Continuous P)
    (h : ∀ᵐ z ∂m.prod m, P z ≤ f z.1 + f z.2 + E) :
    ∀ᵐ x ∂m, P (x,x) ≤ f x + f x + E := by
  filter_upwards [graph_point m hf, Measure.ae_ae_of_ae_prod h] with x hx hrow
  refine hx {z | P (x, z.1) ≤ f x + z.2 + E} ?_ hrow
  exact isClosed_le (hP.comp (continuous_const.prodMk continuous_fst))
    ((continuous_const.add continuous_snd).add continuous_const)

theorem triple_diagonal (hf : Measurable f) {Q : X × X × X → ℝ} (hQ : Continuous Q)
    (h : ∀ᵐ z ∂m.prod (m.prod m), f z.1 + f z.2.1 + f z.2.2 - E ≤ Q z) :
    ∀ᵐ x ∂m, ∀ᵐ y ∂m, f x + f y + f x - E ≤ Q (x,y,x) := by
  filter_upwards [graph_point m hf, Measure.ae_ae_of_ae_prod h] with x hx hrow
  filter_upwards [Measure.ae_ae_of_ae_prod hrow] with y hcol
  refine hx {z | f x + f y + z.2 - E ≤ Q (x,y,z.1)} ?_ hcol
  exact isClosed_le ((continuous_const.add continuous_snd).sub continuous_const)
    (hQ.comp (continuous_const.prodMk (continuous_const.prodMk continuous_fst)))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
