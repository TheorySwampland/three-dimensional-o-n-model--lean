module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Delete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Step

/-! Construct a complete separation step for an actual path from the two visible sides of its physical annulus. -/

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

open StatisticalMechanics

abbrev record (p : Ω → ℝ) (read : Ω → O) (b : Ω → B) (u : Ω → Y) (v : Ω → V)
    (f : Ω → Sheet N A) (W : Sheet N A → Direction) (P : ↥(box N) → Sheet N A → Direction)
    (k r : ℕ) (a : Site) (D : ℕ) (L : Band) : Shield.Record O where
  Ω := Ω
  B := B
  U := Y
  V := V
  I := Fin (k+1)
  A := Option ↥(box N)
  atoms := univ
  q := p
  read := read
  base := b
  inside := u
  outside := v
  gaps := univ
  terms := univ
  potential := input W P f
  tag := assign k r a D L

variable {a : Site} {D : ℕ} {L : Band} {M : ℝ}

theorem realize (h : Prefix p b u v (w ∘ read) i f q U s x k δ)
    (hp : ∀ y, 0 ≤ p y) (hf : Cross.Push p (entries q (box (4*N))) f)
    (ho : Cross.Push p o read)
    (hl : LocalDensity q (order k) N r K W P) (hc : Projects q U s x (order k) N ε W P)
    (hi : Shield.Initial univ o w i k 4 R) (ht : 0 < t)
    (he : t*((k+1:ℝ)*(δ+ε)) + 16*(R+price N k K)/t^2 ≤ η^2)
    (hr : Room N k r a D L)
    (hs : ∀ j : Fin (k+1), ∃ (Ξ : Type) (_ : Fintype Ξ), Nonempty (Half p f b u v a D L j η Ξ))
    (hn : ((univ : Finset (Option ↥(box N))).card:ℝ) ≤ M) (hK : fee k K ≤ M) :
    Step univ o w i k M η := by
  refine ⟨record p read b u v f W P k r a D L,‹Fintype Ω›,rfl,fun g => (ho g).symm,?_,hn,
    enlarge (pull hl hp hf) hK,strips hr hl hs,h.box hp hf hl hc (initial ho hi) ht he⟩
  change (univ : Finset (Fin (k+1))).card = k+1
  rw [card_univ,Fintype.card_fin]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
