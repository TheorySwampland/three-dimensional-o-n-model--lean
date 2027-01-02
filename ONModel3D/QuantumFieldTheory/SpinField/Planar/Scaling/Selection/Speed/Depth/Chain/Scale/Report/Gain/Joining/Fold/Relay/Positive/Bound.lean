module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Control
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the small auxiliary prediction only to estimate the price
of the direct reading. Its replacement always starts from the original
letter kernel on the full cylinder. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Finset PowerSeries WordJet TreeJet
open Exchange.Projection (Bounds)
open scoped Classical

variable {A Ω I J : Type} [Fintype A] [Fintype Ω] [Fintype I] [Fintype J]
    {k : ℕ} {s M δ B η : ℝ}
    {Q : Model Ω} {T : Kernel Ω J} {V : Kernel Ω I}
    {u : I → Direction} {v f g : J → Direction}

theorem reading_bound
    (h : ∀ o, |Q.average T V (fun i => coeff 0 (u i)) o| ≤ 6*B)
    (k : ℕ) (s δ : ℝ) (o : J) :
    testNorm k s (reading Q T V k s δ B u o) ≤ 6*B :=
  cut_bound ((congrArg abs (predict_zero Q T V k s δ u o)).trans_le (h o)) k s

theorem triangle (Q : Model Ω) (T : Kernel Ω J) (k : ℕ) (s : ℝ) (f g v : J → Direction) :
    Q.fare T k s (f-v) ≤ Q.fare T k s (f-g) + Q.fare T k s (g-v) := by
  rw [Model.fare,Model.fare,Model.fare,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (Refine.triangle _ (f i) (g i) (v i)) (Q.charge_nonneg ..)

theorem symmetric (Q : Model Ω) (T : Kernel Ω J) (k : ℕ) (s : ℝ) (f g : J → Direction) :
    Q.fare T k s (f-g) = Q.fare T k s (g-f) := by
  rw [Model.fare,Model.fare]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply,Pi.sub_apply,← neg_sub,map_neg_eq_map]

theorem cut_compare (hg : ∀ i, testNorm k s (g i) ≤ 3*B)
    (hd : Q.fare T k s (f-g) ≤ η) :
    Q.fare T k s ((cut k s B ∘ f)-g) ≤ 5*η :=
  (triangle _ _ _ _ _ f _).trans ((add_le_add (cut_fare hg hd) hd).trans_eq (by ring))

variable {S : Finset Site} {U : Set Site}
    {q : Bounds k} {Q₀ : Model (↥S → A)} {T₀ : Kernel (↥S → A) J}
    {V₀ : Kernel (↥S → A) I}

theorem leg (h : Passage Q₀ k q.s δ q.τ U T₀ V₀)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2)
    (hm : ∀ i, testNorm k q.s (u i) ≤ q.M)
    (hc : ∀ o, |Q₀.average T₀ V₀ (fun i => coeff 0 (u i)) o| ≤ 6*q.B)
    (he : Q₀.fare T₀ k q.s (reading Q₀ T₀ V₀ k q.s δ q.B u - Q₀.predict T₀ V₀ k q.s δ u) ≤ η)
    (hη : q.τ*q.M ≤ η) :
    Leg Q₀ T₀ V₀ U k q.s (6*q.M) η u (reading Q₀ T₀ V₀ k q.s δ q.B u) := by
  have hs : 3*q.M ≤ 6*q.M := by linarith only [q.cost]
  refine ⟨fun i => (hm i).trans (by linarith only [q.cost]),
    fun o => (reading_bound hc k q.s δ o).trans (mul_le_mul_of_nonneg_left q.room (by norm_num)),
    reading_zero Q₀ T₀ V₀ k q.s δ q.B u,_,(h.paired hd hu q.error u q.cost hm).mono (Set.Subset.refl _) hs hη,?_,he⟩
  exact fun o => (Q₀.predict_bound _ _ hd hu u hm o (h.positive o)).trans hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
