module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Algebra.Exchange

/-! At the real point a full exchange and each decoding identity
can be checked on products in the graph algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret

open Finset Reference Translation.Vacuum
open Spherical.Pressure Spherical.Pressure.Fusion
open scoped Classical

variable {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {c : Spherical.Projection.Canvas X} {ι : V →L[ℝ] ↥(c.space ℂ G)} {α : V →L[ℝ] V}
    {J : Type} {P : J → Type} (b : Word.Board c ι α P)
    {R : Type} [CommRing R] [Algebra ℝ R] (z : Word.Letter G P → R)
    (φ : R →ₗ[ℝ] ℝ)
    (hf : ∀ m, b.joint m = (φ (m.map z).prod : ℂ))

include hf in
theorem board : Reads z b.layer.read φ := fun {_ _} h => h.read φ hf

def first (x : V) (i : Finset X) := z (b.atom x i)

variable {Y : Type} {H : Gas Y} {S : Finset (Finset Y)} {F : Gas (Atom (Finset X))}
    [∀ j, NormedAddCommGroup (P j)]
    (r : Registration (blocks F) (Translation.Vacuum.next F b.layer.G b.layer.S) H S J)
    {W : J → b.layer.A} {v : ∀ j, P j}
    (hv : ∀ j ∈ r.domain, W j = b.recorded j (v j))

include hv in
theorem on_label (j : J) (hj : j ∈ r.domain) :
    Interpret z (W j) (label b z v j) := by
  rw [hv j hj]
  exact recorded ..

include hf hv in
theorem board_exchange {B : ℝ} {N : X → Finset X} {d rank : Finset X → ℕ}
    {a : Finset X → ℝ} (x : V)
    (hc : Local b.layer.G b.layer.S id N d B (fun i => (a i:ℂ)))
    (hr : Set.InjOn rank ↑c.live)
    (he : Exchanges (blocks F) (Translation.Vacuum.next F b.layer.G b.layer.S)
      (component b.layer.G b.layer.S a (first b z x)) (r.original (label b z v)) φ) :
    Exchange (blocks F) (Translation.Vacuum.next F b.layer.G b.layer.S)
      (Translation.Vacuum.activity b.layer.G rank b.layer.S (fun i => (a i:ℂ)) (b.layer.graph x))
      (r.original W) b.layer.read := by
  exact exchange (board b z φ hf)
    (fun i _ => activity hc hr (fun j _ => original b z x j) i)
    (fun i _ => registered r (on_label b z r hv) i) he

include hf hv in
theorem board_decode {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {G' : Finset Y → Type} [∀ i, NormedAddCommGroup (G' i)] [∀ i, NormedSpace ℂ (G' i)]
    {c' : Spherical.Projection.Canvas Y} {ι' : U →L[ℝ] ↥(c'.space ℂ G')} {α' : U →L[ℝ] U}
    {J' : Type} {P' : J' → Type} (b' : Word.Board c' ι' α' P')
    {R' : Type} [CommRing R'] [Algebra ℝ R'] (z' : Word.Letter G' P' → R')
    (φ' : R' →ₗ[ℝ] ℝ) (hf' : ∀ m, b'.joint m = (φ' (m.map z').prod : ℂ))
    (y : U) (t : Finset (Finset Y))
    (he : φ (∏ i ∈ t, r.result (label b z v) i) = φ' (∏ i ∈ t, first b' z' y i)) :
    b.layer.read (∏ i ∈ t, r.result W i) = b'.layer.read (∏ i ∈ t, b'.layer.graph y i) := by
  have h₁ := prod (s := t) (fun i _ => result r (on_label b z r hv) i)
  have h₂ := prod (s := t) (fun i _ => original b' z' y i)
  exact (board b z φ hf h₁).trans ((congrArg Complex.ofReal he).trans
    (board b' z' φ' hf' h₂).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret
end
