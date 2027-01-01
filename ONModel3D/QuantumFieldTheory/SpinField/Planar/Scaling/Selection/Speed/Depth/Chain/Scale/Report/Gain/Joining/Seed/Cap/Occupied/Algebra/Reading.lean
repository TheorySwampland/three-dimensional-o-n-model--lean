module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Algebra.Interpret
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Board

/-! Read registered polynomials and pairs of such polynomials on
the common graph algebra. The joint functional is merely bilinear. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret

open Finset MvPolynomial
open Spherical.Pressure
open scoped Classical

variable {σ τ R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]
  {z : σ → R} {w : τ → S} {x : MvPolynomial σ ℂ} {y : MvPolynomial τ ℂ} {u : R} {v : S}

private theorem evaluation {E : Type} [AddCommMonoid E] [Module ℂ E]
    (f : Multiset σ → E) (d : σ →₀ ℕ) :
    Word.evaluate f (monomial d 1) = f d.toMultiset :=
  (basisMonomials σ ℂ).constr_basis ℂ (fun e => f e.toMultiset) _

theorem read (h : Interpret z x u) (φ : R →ₗ[ℝ] ℝ) {f : Multiset σ → ℂ}
    (hf : ∀ m, f m = (φ (m.map z).prod : ℂ)) : Word.read f x = (φ u : ℂ) :=
  h.measured _ φ fun d => (evaluation f d).trans (hf _)

def joint (f : Multiset σ → Multiset τ → ℂ) :
    MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial τ ℂ →ₗ[ℂ] ℂ :=
  Word.evaluate fun m => Word.read (f m)

theorem pair (h : Interpret z x u) (k : Interpret w y v)
    (φ : R →ₗ[ℝ] S →ₗ[ℝ] ℝ) {f : Multiset σ → Multiset τ → ℂ}
    (hf : ∀ m n, f m n = (φ (m.map z).prod (n.map w).prod : ℂ)) :
    joint f x y = (φ u v : ℂ) := by
  refine h.measured ((joint f).flip y) (φ.flip v) ?_
  intro d
  rw [LinearMap.flip_apply,LinearMap.flip_apply,joint,evaluation]
  exact k.read (φ _) (hf _)

variable {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {c : Spherical.Projection.Canvas X} {ι : V →L[ℝ] ↥(c.space ℂ G)} {α : V →L[ℝ] V}
    {J : Type} {P : J → Type} (b : Word.Board c ι α P) (a : Word.Letter G P → R)

theorem original (x : V) (i : Finset X) :
    Interpret a (b.layer.graph x i) (a (b.atom x i)) :=
  letter a (b.atom x i)

variable [∀ j, NormedAddCommGroup (P j)]

def label (v : ∀ j, P j) (j : J) := if v j = 0 then (0:R) else a (b.encode v j)

theorem recorded (v : ∀ j, P j) (j : J) :
    Interpret a (b.recorded j (v j)) (label b a v j) := by
  by_cases h : v j = 0
  · rw [label,ite_eq_left h,Word.Board.recorded,h,Word.slot_zero]
    exact zero _
  rw [label,ite_eq_right h,Word.Board.recorded,Word.slot,ite_eq_right h]
  exact letter a (b.encode v j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret
end
