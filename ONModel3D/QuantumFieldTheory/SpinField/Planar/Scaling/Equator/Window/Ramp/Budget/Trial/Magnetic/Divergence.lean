module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Entropy
import Mathlib.Tactic.Ring

/-! # Conditional log tests for two probability densities -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open Substitute (delta divergence bitCost)

theorem divergence_eq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (hi : Integrable (fun x => Real.log (f x / g x) * f x) μ)
    (h₁ : (∫ x, f x ∂μ) = 1) (h₂ : (∫ x, g x ∂μ) = 1) :
    (∫ x, Real.log (f x / g x) * f x ∂μ) = divergence μ f g := by
  have he (x : Ω) : delta (f x) (g x) = Real.log (f x / g x) * f x - f x + g x := by
    rw [delta,Real.log_div (hf x).ne' (hg x).ne',mul_comm (f x)]
  have h₃ := integrable_of_integral_eq_one h₁
  have h₄ := integrable_of_integral_eq_one h₂
  have ht : Integrable (fun x => Real.log (f x / g x) * f x - f x) μ := hi.sub h₃
  simp only [divergence,he]
  rw [integral_add ht h₄,integral_sub hi h₃,h₁,h₂,sub_add_cancel]

theorem bitCost_eq {u v : Fin 2 → ℝ} (hu : ∀ i, |u i| ≤ 1 / 4)
    (hv : ∀ i, |v i| ≤ 1 / 4) :
    (∫ y, Real.log (Relay.law u y / Relay.law v y) * Relay.law u y ∂fair) = bitCost u v := by
  have hp (w : Fin 2 → ℝ) (hw : ∀ i, |w i| ≤ 1 / 4) (y : Relay.Bit) :
      0 < Relay.law w y := lt_of_lt_of_le (by norm_num) (Relay.law_bound hw y).1
  have hm (w : Fin 2 → ℝ) : (∫ y, Relay.law w y ∂fair) = 1 :=
    (integral_fair _).trans (Relay.law_mass w)
  rw [divergence_eq (hp u hu) (hp v hv) .of_finite (hm u) (hm v),divergence,integral_fair]
  rfl

theorem angleCost_eq (ν : Channel.State) (X : ℝ) {U J P Q : Finset Site}
    (D : Finset White.Tag) (A : Finset Tag) (p : Sample) (hQ : Q ⊆ U \ (J ∪ P)) :
    let f := nextDensity ν X U (J ∪ P) D A p Q
    let g := nextDensity ν X U J D A p Q
    (∫ e, Real.log (f e / g e) * f e ∂reference 2 Q) = divergence (reference 2 Q) f g := by
  intro f g
  have h₁ : Continuous f := nextDensity_continuous ..
  have h₂ : Continuous g := nextDensity_continuous ..
  have hf : ∀ x, 0 < f x := fun _ => nextDensity_pos ..
  have hg : ∀ x, 0 < g x := fun _ => nextDensity_pos ..
  have hm := ((h₁.div h₂ fun x => (hg x).ne').log fun x => (div_pos (hf x) (hg x)).ne').mul h₁
  exact divergence_eq hf hg (hm.integrable_of_hasCompactSupport (.of_compactSpace _))
    (nextDensity_mass ν X U (J ∪ P) D A p hQ)
    (nextDensity_mass ν X U J D A p (hQ.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_left)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
