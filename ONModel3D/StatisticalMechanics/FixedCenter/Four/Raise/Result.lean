module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise.Patch
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise.Magnitude
import Mathlib.Tactic

/-! Real-integral forms of the radius comparison. The corresponding
nonnegative extended-integral statements `lintegral_spin` and
`lintegral_patch` do not need integrability assumptions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise

open MeasureTheory PhaseDiagram LeeYang
open QuantumFieldTheory.SpinField.Critical.Charge
open Moderate.Coupling (Distinct)
open scoped ENNReal

variable {N : ℕ+} {a b c d : Fin N}

private theorem integral_map_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℝ} (hr : 0 ≤ r) {F : Ω → Ω} (hm : Measurable F)
    (hle : μ.map F ≤ ENNReal.ofReal r • μ) {f : Ω → ℝ} (hi : Integrable f μ) (hp : ∀ x, 0 ≤ f x) :
    Integrable (fun x => f (F x)) μ ∧ (∫ x, f (F x) ∂μ) ≤ r * ∫ x, f x ∂μ := by
  have h := hi.smul_measure (c := ENNReal.ofReal r) ENNReal.ofReal_ne_top
  have hf := h.mono_measure hle
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mp hf, ?_⟩
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable]
  refine (integral_mono_measure hle (ae_of_all _ hp) h).trans_eq ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal hr, smul_eq_mul]

theorem integral_spin (hd : Distinct a b c d) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2)
    {f : Spin N → ℝ} (hi : Integrable f (sphereLaw N)) (hp : ∀ s, 0 ≤ f s) :
    Integrable (fun s => f (spin hd ρ s)) (sphereLaw N) ∧
      (∫ s, f (spin hd ρ s) ∂sphereLaw N) ≤ constant N * ∫ s, f s ∂sphereLaw N :=
  integral_map_le (constant_pos N).le (measurable_spin hd ρ) (map_spin_le hd hρ hρ') hi hp

theorem integral_patch {T : Type} [DecidableEq T] [Fintype T] (hd : Distinct a b c d)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) (S : Finset T)
    {f : (T → Spin N) → ℝ} (hi : Integrable f (prior T N)) (hp : ∀ σ, 0 ≤ f σ) :
    Integrable (fun σ => f (patch hd ρ S σ)) (prior T N) ∧
      (∫ σ, f (patch hd ρ S σ) ∂prior T N) ≤ constant N ^ S.card * ∫ σ, f σ ∂prior T N := by
  refine integral_map_le (pow_nonneg (constant_pos N).le S.card)
    (measurable_patch hd ρ S) ?_ hi hp
  rw [ENNReal.ofReal_pow (constant_pos N).le]
  exact map_patch_le hd hρ hρ' S

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise
end
