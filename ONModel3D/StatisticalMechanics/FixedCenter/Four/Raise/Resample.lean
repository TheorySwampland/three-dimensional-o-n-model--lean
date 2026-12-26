module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise.Bound
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Swap
import Mathlib.Tactic

/-! Apply the single-site comparison in a spin product by first
resampling the relevant coordinate. No boundedness is imposed on
the nonnegative reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise

open MeasureTheory PhaseDiagram LeeYang
open QuantumFieldTheory.SpinField.Critical.Charge
open Moderate.Coupling (Distinct)
open scoped ENNReal

variable {N : ℕ+} {a b c d : Fin N}

open LayerBridge.Capacity (splice splice_preserving)
open Function (update)

variable {T : Type} [DecidableEq T] [Fintype T]

theorem lintegral_site (i : T) {f : (T → Spin N) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ σ, f σ ∂prior T N) =
      ∫⁻ σ, ∫⁻ s, f (update σ i s) ∂sphereLaw N ∂prior T N := by
  have he (σ τ : T → Spin N) : splice {i} σ τ = update σ i (τ i) := by
    funext j
    by_cases hj : j = i
    · simp [hj, splice]
    · simp [splice, hj]
  have hp := measurePreserving_fst.comp (splice_preserving (N := N) ({i} : Finset T))
  have h : (∫⁻ p, f (splice {i} p.1 p.2) ∂(prior T N).prod (prior T N)) =
      ∫⁻ σ, f σ ∂prior T N := hp.lintegral_comp hf
  have hm : Measurable fun p : (T → Spin N) × (T → Spin N) => f (splice {i} p.1 p.2) :=
    hf.comp hp.measurable
  rw [← h, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun σ => ?_
  simp only [he]
  exact (measurePreserving_eval (fun _ : T => sphereLaw N) i).lintegral_comp
    (hf.comp (measurable_update σ))

theorem lintegral_at (hd : Distinct a b c d) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2)
    (i : T) {f : (T → Spin N) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ σ, f (update σ i (spin hd ρ (σ i))) ∂prior T N) ≤
      ENNReal.ofReal (constant N) * ∫⁻ σ, f σ ∂prior T N := by
  have hm : Measurable fun σ => f (update σ i (spin hd ρ (σ i))) :=
    hf.comp ((measurable_update' (a := i) (X := fun _ : T => Spin N)).comp
      (measurable_id.prodMk ((measurable_spin hd ρ).comp (measurable_pi_apply i))))
  rw [lintegral_site i hm, lintegral_site i hf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun σ => ?_
  simp only [Function.update_self, Function.update_idem]
  exact lintegral_spin hd hρ hρ' (hf.comp (measurable_update σ))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise
end
