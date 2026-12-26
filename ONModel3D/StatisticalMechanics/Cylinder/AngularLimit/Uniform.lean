module

public import ONModel3D.StatisticalMechanics.Cylinder.AngularLimit.Atom
public import ONModel3D.StatisticalMechanics.Cylinder.Frame.Uniform
import Mathlib.Tactic

/-! The stationary direction is the uniform spin. Common rotations may be chosen from the first layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit

open Direction MeasureTheory Filter
open Cylinder.Frame (normal)
open scoped Topology ENNReal InnerProductSpace

variable {N L : ℕ+} {β ρ μ ε : ℝ} {R : ℕ}

open Cylinder.Frame
open Character (haar)

theorem normal_preserving (hN : 2 ≤ N.val) (L : ℕ+) (β : ℝ) :
    MeasurePreserving normal (Stationary.law N L β) (sphereLaw N) := by
  refine ⟨measurable_normal, Measure.ext fun A ha => ?_⟩
  rw [Measure.map_apply measurable_normal ha]
  let Z := (fun p : GroupO N × Layer N L => act p.1 (normal p.2)) ⁻¹' A
  have hz : MeasurableSet Z := ((continuous_act N).measurable.comp
    (measurable_fst.prodMk (measurable_normal.comp measurable_snd))) ha
  have hg (g : GroupO N) : Stationary.law N L β (Prod.mk g ⁻¹' Z) =
      Stationary.law N L β (normal ⁻¹' A) := by
    rw [← (Stationary.turn_preserving L β g).measure_preimage
      (measurable_normal ha).nullMeasurableSet]
    apply measure_congr
    filter_upwards [mean_ne_zero hN L β] with s hs
    change (act g (normal s) ∈ A) ↔ (normal (Vacuum.turn L g s) ∈ A)
    rw [normal_turn g hs]
  have hs (s : Layer N L) : haar (GroupO N) ((fun g => (g, s)) ⁻¹' Z) = sphereLaw N A := by
    have he : ((fun g => (g, s)) ⁻¹' Z) =
        (fun g => g * pick (normal s)) ⁻¹' (column ⁻¹' A) := by
      ext g
      change act g (normal s) ∈ A ↔ column (g * pick (normal s)) ∈ A
      rw [column_right]
    rw [he, (measurePreserving_mul_right _ _).measure_preimage
      (continuous_column.measurable ha).nullMeasurableSet]
    exact (uniform N).measure_preimage ha.nullMeasurableSet
  have h := (Measure.prod_apply (μ := haar (GroupO N)) (ν := Stationary.law N L β) hz).symm.trans
    (Measure.prod_apply_symm hz)
  simpa only [hg, hs, lintegral_const, measure_univ, mul_one] using h

theorem average (hN : 2 ≤ N.val) (β : ℝ)
    {F : Layer N L × Layer N L → ℝ} (hm : StronglyMeasurable F)
    (hi : ∀ (g : GroupO N) s t, layerMean s ≠ 0 → layerMean t ≠ 0 →
      F (Vacuum.turn L g s, Vacuum.turn L g t) = F (s, t)) :
    (∫ z, F z ∂Facing.reference N L β) = ∫ z, F z ∂Facing.independent N L β := by
  let ν := (Facing.draw N L β).prod (Stationary.law N L β)
  have h (X : Facing.Draw N L × Layer N L → Layer N L × Layer N L) {μ : Measure _}
      (hp : MeasurePreserving X ν μ) :
      (∫ z, F z ∂μ) = ∫ p, F (X p) ∂ν := by
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  rw [h _ (Facing.pair_preserving N L β), h _ (Facing.forget N L β)]
  have he : ∀ᵐ z ∂Facing.independent N L β, layerMean z.1 ≠ 0 ∧ layerMean z.2 ≠ 0 :=
    ((Measure.quasiMeasurePreserving_fst.ae (mean_ne_zero hN L β))).and
      (Measure.quasiMeasurePreserving_snd.ae (mean_ne_zero hN L β))
  apply integral_congr_ae
  filter_upwards [(Facing.forget N L β).quasiMeasurePreserving.ae he] with p hp
  exact hi (Facing.rotation p.1) p.1.1 p.2 hp.1 hp.2

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit
end
