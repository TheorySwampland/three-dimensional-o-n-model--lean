module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Bound
import Mathlib.Tactic.Ring

/-! Simultaneously negating the two spin coordinates selects words of odd
total degree. In the selected terms either color can have degree zero. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic

open MeasureTheory PhaseDiagram QuantumFieldTheory.SpinField.Planar.Stress.Fixed
open Construction Construction.Displacement
open Fold (count skew M)

variable {m n r : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable}

theorem project_smul (c : ℝ) (X : Observable) : project (c • X) = c • project X := by
  funext σ
  simp only [project, skew, Fold.flip, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Function.comp_apply]
  ring

theorem project_sum {ι : Type*} (s : Finset ι) (X : ι → Observable) :
    project (∑ i ∈ s, X i) = ∑ i ∈ s, project (X i) := by
  funext σ
  simp only [project, skew, Fold.flip, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Function.comp_apply,
    Finset.sum_apply, ← Finset.mul_sum, Finset.sum_sub_distrib]

private theorem field_sign (r : ℕ) (w : Site → ℝ) (i : Fin 2) (σ : SpinConfiguration 2) :
    Signal.field (box r) w i (rotateConfig (LinearIsometryEquiv.neg ℝ) σ) =
      (-1:ℝ) * Signal.field (box r) w i σ := by
  rw [Signal.field, Signal.field, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change w x * -((σ x).val i) = -1 * (w x * (σ x).val i)
  ring

theorem word_sign (r : ℕ) (i : Fin m → Fin 2) (w : Fin m → Site → ℝ)
    (σ : SpinConfiguration 2) :
    Fold.word r i w (rotateConfig (LinearIsometryEquiv.neg ℝ) σ) =
      (-1:ℝ)^(count i 0 + count i 1) * Fold.word r i w σ := by
  have h := Fold.prod_colors i (fun _ => (-1 : ℝ))
  rw [← pow_add] at h
  simp only [Fold.word, Finset.prod_apply, field_sign, Finset.prod_mul_distrib, h]

theorem project_word (r : ℕ) (i : Fin m → Fin 2) (w : Fin m → Site → ℝ) :
    project (Fold.word r i w) = 0 ∨
      _root_.Odd (count i 0 + count i 1) ∧
      project (Fold.word r i w) = (1/2:ℝ) • skew (Fold.word r i w) := by
  by_cases h : _root_.Odd (count i 0 + count i 1)
  · refine .inr ⟨h, ?_⟩
    have hs : (1/2:ℝ) • (Fold.word r i w -
        Fold.word r i w ∘ rotateConfig (LinearIsometryEquiv.neg ℝ)) = Fold.word r i w := by
      funext σ
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Function.comp_apply, word_sign,
        h.neg_one_pow]
      ring
    rw [project, hs]
  left
  have hs := Nat.not_odd_iff_even.mp h
  funext σ
  simp [project, skew, Fold.flip, word_sign, hs.neg_one_pow]

theorem project_local (hX : Fold.Word ν n r X) : InBox ν (3*r) (project X) := by
  obtain ⟨hc,hd⟩ := Report.Expansion.word_properties hX
  obtain ⟨m,_,i,w,_,he⟩ := hX
  change X = Fold.word (3*r) i w at he
  subst X
  rcases project_word (3*r) i w with h | ⟨_,h⟩
  · rw [h]
    exact .const _ _ 0
  rw [h]
  have hf : Continuous (Fold.flip (Fold.word (3*r) i w)) :=
    hc.comp (continuous_pi fun x => continuous_apply (M x))
  refine inBox_bounded ν (.of_continuous (continuous_const.smul (hc.sub hf))) ?_
  intro σ τ hh
  have ht : Fold.word (3*r) i w (σ ∘ M) = Fold.word (3*r) i w (τ ∘ M) :=
    hd (fun x hx => hh _ (Fold.M_mem.mpr hx))
  simp only [skew, Pi.smul_apply, Pi.sub_apply, hd hh, Fold.flip, ht]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic
