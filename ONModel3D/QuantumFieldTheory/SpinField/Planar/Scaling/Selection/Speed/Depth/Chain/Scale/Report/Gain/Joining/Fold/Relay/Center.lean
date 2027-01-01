module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Table
import Mathlib.Tactic.Ring

/-! Read the centered covariance and all normalization factors without assuming unit signed mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {Ω κ : Type} [Fintype Ω] [Fintype κ]

open Actual.Ancestor.Insert (pair)
open Reference

def center (Q : Model Ω) (X : Ω → Direction) : Ω → Direction :=
  fun v => X v * Q.law 1 - Q.law X

theorem center_pair (Q : Model Ω) (X O : Ω → Direction) :
    Q.law (O * center Q X) = Q.law (X * O) * Q.law 1 - Q.law X * Q.law O := by
  rw [mul_comm (Q.law X),← Q.law_mul,← Q.law_mul]
  have h : O * center Q X =
      (fun v => (X * O) v * Q.law 1) - (fun v => O v * Q.law X) := by
    funext v
    simp only [Pi.mul_apply,Pi.sub_apply,center]
    ring
  rw [h]
  simp only [Model.law,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem center_vacuum (Q : Model Ω) (X : Ω → Direction) :
    Q.law (center Q X) = 0 := by
  simpa only [one_mul,mul_one,sub_self] using center_pair Q X 1

theorem center_read (Q : Model Ω) (X : Ω → Direction) (f : Ω → ℝ) :
    Q.law ((C ∘ f) * center Q X) = pair Q.law f X :=
  center_pair Q X (C ∘ f)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s j : ℕ}

def marked (m : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (s j : ℕ) (w : List Signal.Mark) (x : X) (a : ↥(Lag.sites j w) → A) :=
  C (Lag.product j w m a) * Lag.normalize m U s j w x

theorem insert_read (h : Baseline U s (-(j:ℤ))) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark) (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X) :
    let Q := table h (Lag.sites j w) x
    Lag.insertMarked m U s j w V x y =
      Q.law (marked m U s j w x * center Q (V x y ∘ Lag.core j w)) := by
  intro Q
  have hc := center_read Q (V x y ∘ Lag.core j w) (Lag.product j w m)
  change pair Q.law (Lag.product j w m) _ * _ = _
  rw [← hc,← Q.law_mul]
  congr 1
  funext a
  simp only [Pi.mul_apply,marked,Function.comp_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
