module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Prefix

/-! Transfer each step of the common path to the actual density on the fine carrier. -/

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

def price (N k : ℕ) (K : ℝ) :=
  Shield.cost (univ : Finset (Option ↥(box N))).card k (fee k K)

theorem Prefix.box (h : Prefix p b u v z i f q U s x k δ)
    (hp : ∀ y, 0 ≤ p y) (hf : Cross.Push p (entries q (box (4*N))) f)
    (hl : LocalDensity q (order k) N r K W P) (hc : Projects q U s x (order k) N ε W P)
    (hi : Shield.Initial univ p z i k 4 R) (ht : 0 < t)
    (he : t*((k+1:ℝ)*(δ+ε)) + 16*(R+price N k K)/t^2 ≤ η^2) :
    Shield.Box univ p b u v (Shield.density univ (input W P f)) z i k η := by
  have hw := (pull hl hp hf).fourth
  have hr {D : Type} {a : Ω → D} {G : Ω → Direction}
      (hg : Row p a G f q U s x k δ) (hm : Shield.size univ p k 4 G ≤ R) :
      Near univ p k G (project univ p a (Shield.density univ (input W P f))) η :=
    (hg.comparison.variation hl hc).upgrade (fun y _ => hp y) hg.onKey ht hm hw he
  exact ⟨hr h.all hi.all,hr h.base hi.base,hr h.earlier hi.earlier,hr h.inside hi.inside⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
