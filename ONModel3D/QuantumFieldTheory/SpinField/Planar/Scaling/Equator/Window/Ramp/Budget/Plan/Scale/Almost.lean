module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Height
import Mathlib.Tactic.Choose

/-! Almost everywhere measurability in the height suffices, since the
two random tables are finite. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid.MagneticPrice

open Finset StatisticalMechanics MeasureTheory Scale
open Trial.Magnetic (Tag)
open scoped ENNReal

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid ν R N} {U V : Finset Site}
    {F : Finset Tag → ℝ} {E A : ℝ} (p : t.MagneticPrice U V F E A)
    {c : Site}

include p

theorem completed_ae (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (G : X → Finset Tag → ℝ≥0∞) (hm : ∀ L, Inside V L → AEMeasurable (fun x => G x L) μ)
    (hp : ∀ L, Inside V L → 0 ≤ F L)
    (hg : ∀ L, Inside V L → (∫⁻ x, G x L ∂μ) ≤ ENNReal.ofReal (F L)) :
    (∫⁻ x, ∫⁻ ω, ∫⁻ z, G x (t.complete U ω z) ∂t.exits U ∂(t.law U).toMeasure ∂μ) ≤
      ENNReal.ofReal (F ∅ + (t.B U).card * E +
        512000 * A * ((1 + 18/epsilon t.α) * t.J * t.C * N^(-epsilon t.α/2))) := by
  classical
  unfold AEMeasurable at hm
  choose! G' hm' he using hm
  have h : ∀ᵐ x ∂μ, ∀ ω z, G x (t.complete U ω z) = G' (t.complete U ω z) x :=
    ae_all_iff.mpr fun ω => ae_all_iff.mpr fun z => he _ (p.record_inside ω z univ)
  refine le_trans ?_ (p.completed_height hu hn μ (fun x L => G' L x) hm' hp ?_)
  · exact le_of_eq (lintegral_congr_ae (h.mono fun x hx =>
      lintegral_congr fun ω => lintegral_congr fun z => hx ω z))
  · intro L hL
    exact (lintegral_congr_ae (he L hL)).symm.le.trans (hg L hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid.MagneticPrice
