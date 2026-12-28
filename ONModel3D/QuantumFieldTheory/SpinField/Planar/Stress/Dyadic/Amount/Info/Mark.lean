module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Perimeter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Gibbs.Zero

/-!
# The measurable score of one candidate block

The sum over pinned subsets is finite and bounded with a cap at one.
The factor one half converts the variation norm to a disagreement
probability. Unused observation coordinates do not enter the score.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

variable (c : Site) (L : ℕ) {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u)) (y : I × Fin 2 → ℝ)
    (v : Site)

def mark (σ : SpinConfiguration 2) : ℝ :=
  min 1 ((∑ J ∈ pinsets v, localGap c L S hS y v J σ) / 2)

theorem mark_range (σ : SpinConfiguration 2) :
    mark c L S hS y v σ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (Finset.sum_nonneg fun _ _ => localGap_nonneg ..)
    zero_le_two), min_le_left _ _⟩

theorem mark_ge {J : Finset Site} (hj : J ∈ pinsets v) (σ : SpinConfiguration 2) :
    localGap c L S hS y v J σ ≤ 2 * mark c L S hS y v σ := by
  have h₁ := (le_abs_self _).trans ((localGap_fixed c L S hS y v J).2 σ)
  have h₂ := Finset.single_le_sum (f := fun K => localGap c L S hS y v K σ)
    (fun _ _ => localGap_nonneg ..) hj
  unfold mark
  rw [mul_min_of_nonneg _ _ zero_le_two,mul_one,mul_div_cancel₀ _ two_ne_zero]
  exact le_min h₁ h₂

theorem mark_depends (hlocal : ∀ u, Local L (S u)) :
    DependsOn (mark c L S hS y v) (ball c L v 4 : Set Site) := by
  intro σ τ he
  exact congrArg (fun t => min (1 : ℝ) (t / 2))
    (Finset.sum_congr rfl fun J hJ => localGap_depends S hS y hlocal hJ he)

theorem mark_test : Test (mark c L S hS y v) 1 := by
  refine ⟨measurable_const.min ((Finset.measurable_fun_sum _ (fun J _ =>
    (localGap_fixed c L S hS y v J).1)).div_const _),fun σ => ?_⟩
  exact (abs_of_nonneg (mark_range c L S hS y v σ).1).trans_le (mark_range c L S hS y v σ).2

theorem mark_ignore (z : I × Fin 2 → ℝ) (h : ∀ u, y u = z u ∨ S u = 0) :
    mark c L S hS y v = mark c L S hS z v := by
  funext σ
  refine congrArg (fun t => min (1 : ℝ) (t / 2)) (Finset.sum_congr rfl fun J _ => ?_)
  simp only [localGap,pinned,reference,conditioned,post_zero_coordinates _ S hS y z h]

theorem measurable_mark {U : Type} [MeasurableSpace U] {R : U → I × Fin 2 → Observable}
    (hR : ∀ u i, Measurable (R u i))
    (hm : ∀ i, Measurable fun p : U × SpinConfiguration 2 => R p.1 i p.2)
    {z : U → SpinConfiguration 2} {Y : U → I × Fin 2 → ℝ}
    (hY : Measurable Y) (hz : Measurable z) :
    Measurable fun u => mark c L (R u) (hR u) (Y u) v (z u) := by
  unfold mark
  exact measurable_const.min ((Finset.measurable_fun_sum _ fun J _ =>
    (localGap_test c L v J hR hm hY hz).1).div_const _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
