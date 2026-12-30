module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Retain

/-! The sum of all density and clipping violations bounds the cost of discarding the sample. -/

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

variable [MeasurableSingletonClass V]

include s hξ

theorem overflow_bound (hD : 0 ≤ D) (hB : 0 < B) (hi : i ∈ box (3*R+2*L)) :
    cost J.θ T ξ (fun t x w => overflow B (J.A t i x) + overflow B (J.A t i w)) ≤
    D*(C/B^2 + E) + D*(C/B^2) := by
  have ht (t) : J.Q.mean (overflow B ∘ J.A t i) ≤ C/B^2 :=
    overflow_moment hB (s.projected.moment i hi t)
  rw [cost_add]
  exact add_le_add (s.left_reading hξ hD hi (overflow B) (overflow_nonneg B) (overflow_one B) ht)
    (s.right_cost hξ hD (fun t => overflow B ∘ J.A t i) (fun _ _ => overflow_nonneg _ _) ht)

variable [Fintype U] [MeasurableSingletonClass U]

theorem discarded (hD : 0 ≤ D) (hB : 0 < B) :
    cost J.θ T ξ (J.violations T ξ p D L' L (M'*L'^4) B) ≤
      (box (3*R'+2*L')).card * (2*(D*E)) +
      (box (3*R+2*L)).card * (D*(C/B^2+E) + D*(C/B^2)) := by
  unfold Joint.violations
  rw [cost_add,cost_sum J.θ T ξ _ (fun j _ x _ => J.flag T ξ p D (M'*L'^4) j x),
    cost_sum J.θ T ξ _ (fun i t x w => overflow B (J.A t i x) + overflow B (J.A t i w))]
  refine add_le_add ?_ ?_
  · refine (sum_le_card_nsmul _ _ _ ?_).trans_eq (nsmul_eq_mul _ _)
    exact fun j hj => s.alarm_bound hξ hD hj
  refine (sum_le_card_nsmul _ _ _ ?_).trans_eq (nsmul_eq_mul _ _)
  exact fun i hi => s.overflow_bound hξ hD hB hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Stage
end
