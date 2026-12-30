module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Contrast
import Mathlib.Tactic.Linarith

/-! Isolate one integral positive part after controlling the projected source and logarithm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Stage

open Finset Reference Reflect
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Reflect.Trial (Admissible payment payment_mono payment_add payment_sum payment_sum_le)
open scoped Classical

variable {Ω Θ U V : Type} [Fintype Ω] [Fintype Θ]
    [Nonempty U] [MeasurableSpace U]
    [Nonempty V] [Fintype V] [MeasurableSpace V] {R' R L' L M' M : ℕ}
    {J : Joint Ω Θ U V R' R} {T : Θ → Pairing V Ω R} {p : Letters U} {q : Letters V}
    {F : ∀ s, Word U s → ℝ} {G : ∀ s, Word V s → ℝ} {a C ε H E : ℝ}
    {ξ : Word V (8*R) → Word V (8*R) → ℝ} {D B : ℝ} {i : Site}
    (s : Stage J T p F q G L' L M' M a C ε H E)
    (hξ : Admissible q (M*L^4) (2*R) (3*R+2*L) D ξ)

include s hξ

/-- Cost of the true-prefix comparison for one phase. -/
theorem log_phase (hD : 0 ≤ D) (t : Θ) :
    payment ξ (fun y z => max 0 ((T t y z).mean (J.adjusted p F L' L t) -
      Real.log (entries q (box (8*R)) y / entries q (box (8*R)) z))) ≤ D*E := by
  obtain ⟨e,he,hb,hc⟩ := s.draw.comparison t
  have hp := J.posterior_nonneg s.positive he
  rw [← J.posterior_sum s.positive] at hb
  refine le_trans ?_ ((hξ.right hp).trans (mul_le_mul_of_nonneg_left hb hD))
  refine payment_mono hξ.nonneg fun y z hy => max_le (hp z) ?_
  exact sub_le_iff_le_add'.mpr (hc y z (hξ.outer y z hy))

theorem log_error (hD : 0 ≤ D) :
    payment ξ (fun y z => max 0 (run J.θ T (J.adjusted p F L' L) y z -
      Real.log (entries q (box (8*R)) y / entries q (box (8*R)) z))) ≤ D*E := by
  let g := fun y z => Real.log (entries q (box (8*R)) y / entries q (box (8*R)) z)
  let f := fun t y z => (T t y z).mean (J.adjusted p F L' L t)
  let e := fun t y z => max 0 (f t y z - g y z)
  have he : J.θ.mean (fun t => payment ξ (e t)) ≤ D*E :=
    J.θ.mean_le fun t => s.log_phase hξ hD t
  rw [← phase_swap] at he
  refine le_trans ?_ he
  refine payment_mono hξ.nonneg fun y z _ => max_le
    (J.θ.mean_nonneg fun _ => le_max_left _ _) ?_
  have hm : J.θ.mean (fun t => f t y z - g y z) ≤ J.θ.mean (fun t => e t y z) :=
    J.θ.mean_mono fun t => le_max_right _ _
  rw [Law.mean_sub,Law.mean_const] at hm
  exact hm

variable [MeasurableSingletonClass V]

/-- Strip the comparison and projection errors, retaining a single
positive-part integral on the two full records. -/
theorem reduce (hD : 0 ≤ D) (hB : 0 < B) :
    payment ξ (fun y z => max 0 (defect q G L (3*R+2*L) y z)) ≤
    (box (3*R+2*L)).card * (D * (B*E + 2*(C/B+ε))) + D*E +
      cost J.θ T ξ (fun t x w => max 0 (J.contrast L B t x w - J.adjusted p F L' L t x w)) := by
  have he := add_le_add (s.contrast_error hξ hD hB) (s.log_error hξ hD)
  rw [← payment_add] at he
  refine le_trans ?_ (add_le_add he le_rfl)
  rw [cost,← payment_add]
  refine payment_mono hξ.nonneg fun y z _ => ?_
  have hr : run J.θ T (fun t x w => J.contrast L B t x w - J.adjusted p F L' L t x w) y z ≤
      run J.θ T (fun t x w => max 0 (J.contrast L B t x w - J.adjusted p F L' L t x w)) y z :=
    J.θ.mean_mono fun t => (T t y z).mono fun _ _ _ => le_max_right _ _
  rw [run_sub] at hr
  refine max_le (add_nonneg (add_nonneg (abs_nonneg _) (le_max_left _ _))
    (run_nonneg _ _ (fun _ _ _ => le_max_left _ _) _ _)) ?_
  let Δ := windowField G (3*L) (3*R+2*L) y - windowField G (3*L) (3*R+2*L) z
  let ℓ := Real.log (entries q (box (8*R)) y / entries q (box (8*R)) z)
  change Δ - ℓ ≤ _
  have ht := neg_le_abs (run J.θ T (J.contrast L B) y z - Δ)
  have hl := le_max_right 0 (run J.θ T (J.adjusted p F L' L) y z - ℓ)
  unfold Δ ℓ at *
  linarith only [ht,hl,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Stage
end
