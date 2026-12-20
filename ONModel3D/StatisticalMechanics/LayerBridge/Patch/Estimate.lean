module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Reading
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Sensitivity
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Observed
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Retention

/-! The error of a finite positive sign boundary is read through the
actual amplitudes. Transfer the eventual lower bound for this continuous
test using retention, os/vector/patch.md, lines 47–54. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Amplitude (read direction profile)
open AxialComparison (otherBlock)
open Sign (Assignment)
open scoped unitInterval

variable {D T Λ B A : Finset Site} {β : ℝ} {ρ : Site → ℝ}
open Activation (pr continuous_pr Record)
open Amplitude (length_nonneg length_le continuous_length)
variable {N : ℕ+} {i j : Fin N} {μ : ProbabilityMeasure (SpinConfiguration N)}
  {l h w s : ℕ}
open Amplitude (axis)

def localCost (i j : Fin N) (β : ℝ) (h : ℕ) (x : Site)
    (U : Record i j) : (↥(cell h x) → I) → ℝ :=
  cost β (cell h x) (Amplitude.length U) x

theorem continuous_localCost (i j : Fin N) (β : ℝ) (h : ℕ) (x : Site) :
    Continuous (localCost i j β h x).uncurry := by
  let f (p : Record i j × (↥(cell h x) → I)) := (Amplitude.length p.1,p.2)
  change Continuous ((fun p : (Site → ℝ) × (↥(cell h x) → I) =>
    cost β (cell h x) p.1 x p.2) ∘ f)
  have hf : Continuous f := ((continuous_length i j).comp continuous_fst).prodMk continuous_snd
  exact (continuous_cost β (cell h x) x).comp hf

def expense (i j : Fin N) (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N))
    (h s : ℕ) : ℝ :=
  eta i j β μ h + volume h * (24 * |β| * delta i j β μ s)

theorem expense_nonneg (i j : Fin N) (hβ : 0 ≤ β)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (h s : ℕ) : 0 ≤ expense i j β μ h s :=
  add_nonneg (eta_nonneg i j hβ μ h) (mul_nonneg (volume_nonneg h)
    (mul_nonneg (by positivity) (delta_nonneg i j β μ s)))

theorem cost_bound {hij : i ≠ j} (hβ : 0 ≤ β) (ht : IsTranslationInvariant μ)
    (hr : Hidden.Retains hij β μ μ) {x : Site} (g : cell h x ⊆ D)
    (hs : ∀ y ∈ cell h x, cell s y ⊆ D) :
    (∫ ξ, reading g β (localCost i j β h x) (pr i j ξ) ∂μ.toMeasure) ≤
      expense i j β μ h s := by
  rw [expense, eta_eq i j β ht h x, ← card_cell h x, ← sub_le_iff_le_add]
  apply hr.lower _ ((continuous_localMag (axis i) β h x).fun_add
    (continuous_localMag (axis j) β h x))
  filter_upwards [eventually_ge_atTop D] with Λ e
  change D ⊆ Λ at e
  rw [← integral_cost hij β μ (g.trans e), sub_le_comm]
  have hc := continuous_localCost i j β h x
  have hu := reading_diff g e hβ ht hs (by positivity : 0 ≤ 24 * |β|) hc
    (fun U => abs_cost_sub β (length_nonneg U) (length_le U) x)
  change (∫ ξ, reading g β (localCost i j β h x) (pr i j ξ) ∂μ.toMeasure) -
    (∫ ξ, reading (g.trans e) β (localCost i j β h x) (pr i j ξ) ∂μ.toMeasure) ≤ _
  rw [← integral_sub (integrable_reading g β μ hc) (integrable_reading (g.trans e) β μ hc)]
  exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans hu)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
