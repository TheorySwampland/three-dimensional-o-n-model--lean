module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Weak.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One normalized observation and its signed outer reading. The
intermediate prediction can be used against arbitrary exterior tests.
The last change is charged only under its own reporting distribution. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {S : Finset Site}
    {k : ℕ} {s M η L ε : ℝ} {U D : Set Site}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) J} {V : Kernel (↥S → A) I}
    {u : I → Direction} {f : J → Direction}

structure Leg (Q : Model (↥S → A)) (T : Kernel (↥S → A) J)
    (V : Kernel (↥S → A) I) (U : Set Site) (k : ℕ) (s M η : ℝ)
    (u : I → Direction) (f : J → Direction) : Prop where
  price : ∀ i, testNorm k s (u i) ≤ M
  bound : ∀ o, testNorm k s (f o) ≤ M
  zero : ∀ o, coeff 0 (f o) = Q.average T V (fun i => coeff 0 (u i)) o
  replacement : ∃ v : J → Direction,
    Pair Q k s U (report V u) (report T v) M η ∧
    (∀ o, testNorm k s (v o) ≤ M) ∧ Q.fare T k s (f-v) ≤ η

theorem Leg.mono (h : Leg Q T V U k s M η u f) (hD : U ⊆ D)
    (hM : M ≤ L) (hη : η ≤ ε) : Leg Q T V D k s L ε u f := by
  obtain ⟨v,hv,ht,he⟩ := h.replacement
  exact ⟨fun i => (h.price i).trans hM,fun i => (h.bound i).trans hM,h.zero,
    v,hv.mono hD hM hη,fun i => (ht i).trans hM,he.trans hη⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
