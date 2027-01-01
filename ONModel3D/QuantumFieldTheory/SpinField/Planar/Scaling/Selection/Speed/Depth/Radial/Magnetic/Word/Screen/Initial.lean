module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Compare

/-! The crude prefix estimates pull back to any realization of the same path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen

open Finset WordJet PowerSeries
open WordJet.Refine (project)
open WordJet.Shield (Near project_const project_eq)
open scoped Classical

variable {Ω B : Type} [Fintype Ω] {p : Ω → ℝ} {b : Ω → B}
    {F G : Ω → Direction} {d k : ℕ} {δ η K : ℝ}

open Critical Reference
open Magnetic.Word.Survey (Sheet LocalDensity Projects innerSheet)
variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {q : Letters A}
    {U : Reference.Expansion ℕ A X} {s N r : ℕ} {x : X}
    {W : Sheet N A → Direction} {P : ↥(box N) → Sheet N A → Direction}
    {f : Ω → Sheet N A} {ε t : ℝ}

variable {Y V : Type} {u : Ω → Y} {v : Ω → V} {z : Ω → Thread.Chain Direction}
    {i : ℕ} {R : ℝ}

variable {O : Type} [Fintype O] {w : O → Thread.Chain Direction}
    {o : O → ℝ} {read : Ω → O} {m : ℕ}

theorem transfer_size (h : Cross.Push p o read) (F : O → Direction) (k m : ℕ) :
    Shield.size univ p k m (F ∘ read) = Shield.size univ o k m F :=
  h (fun y => testNorm k 1 (F y)^m)

theorem initial (h : Cross.Push p o read) (hi : Shield.Initial univ o w i k m R) :
    Shield.Initial univ p (w ∘ read) i k m R :=
  ⟨(transfer_size h (fun y => (w y).full (i+1)) k m).trans_le hi.all,
    (transfer_size h (fun y => (w y).near i) k m).trans_le hi.base,
    (transfer_size h (fun y => (w y).full i) k m).trans_le hi.earlier,
    (transfer_size h (fun y => (w y).added i) k m).trans_le hi.inside⟩

theorem enlarge {I : Type} {T : Finset I} {H : I → Ω → Direction}
    (h : Shield.Potentials univ p T H k K) (hK : K ≤ R) :
    Shield.Potentials univ p T H k R :=
  ⟨h.nonneg,h.mass,h.one.trans hK,h.zero,fun i hi => (h.moment i hi).trans hK⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
