module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Layer.Fee

/-! The finite list has independent local expressions on every
entry. They need agree with the common valuation only when
restricted to preparations exterior to the entire chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Layer

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}
    {P Q R B : VonNeumannAlgebra H} {I E O T V : Set ℂ}
    {c : ℂ} {s i o : ℝ}

open Cell (InteriorExact ExteriorExact Resolves index algebra tile)
open UniqueCFT.Entropy.PulseWord.Algebra (join_le join_mono)

variable {A : Set ℂ} {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}

open Cell (envelope)
open Subchart (clip single)
open Twist.Mesh (outside mass)

variable {κ p q u t b a δ : ℝ} {k N : ℕ}
    {f : H → Finset (Finset ι) → ℝ}

variable {i₀ o₀ : Bool → ℝ} {L : ℕ → Set ℂ}

local notation "V₀" => Exact.outer q u t
local notation "D₀" => clip V₀ D
local notation "W₀" => Fan.window k (Exact.multiplier t)
local notation "F₀" => Mesh.mass M Ω (Exact.outer q u t) b (Subchart.clip (Exact.outer q u t) D) f

def rootFee (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (κ b : ℝ) (D : ι → Set ℂ)
    (p q : ℝ) (i o : Bool → ℝ) (d : Bool) :=
  fee M Ω κ b D (ball 0 (i d)) (ball 0 (if d then q else p)) (ball 0 (o d))

def leafFee (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (κ b : ℝ) (D : ι → Set ℂ)
    (k N : ℕ) (p q t : ℝ) (L : ℕ → Set ℂ) (j : ℕ) (d : Bool) :=
  fee M Ω κ b D ∅ (Exact.piece k p q N j true d t) (L j)

def terms (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (κ b : ℝ) (D : ι → Set ℂ)
    (k N : ℕ) (p q t : ℝ) (i o : Bool → ℝ) (L : ℕ → Set ℂ) :
    Book.Index k N → H → ℝ :=
  let X := rootFee M Ω κ b D p q i o
  let Y := leafFee M Ω κ b D k N p q t L
  Book.entry (X false) (X true) (fun j x => Y j true x - Y j false x) (Mesh.charge M Ω k p q t)

structure Catalogue (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (κ b : ℝ) (D : ι → Set ℂ)
    (k N : ℕ) (p q u t : ℝ) (i o : Bool → ℝ) (L : ℕ → Set ℂ) : Prop where
  main : ∀ d : Bool, Fixed M Ω κ b D (Exact.outer q u t) (ball 0 (i d))
    (ball 0 (if d then q else p)) (ball 0 (o d))
  last : ∀ j < count k N, ∀ d : Bool,
    Fixed M Ω κ b D (Exact.outer q u t) ∅ (Exact.piece k p q N j true d t) (L j)

namespace Catalogue

variable [TopologicalSpace.SeparableSpace H]

theorem roots (w : Catalogue M Ω κ b D k N p q u t i₀ o₀ L)
    (r : Mesh.Row M Ω k N p q u t b (Subchart.clip (Exact.outer q u t) D) f)
    (h : p ≤ q) (hx : Blend.Prepared (Mesh.outside M u) Ω x) (d : Bool) :
    rootFee M Ω κ b D p q i₀ o₀ d x = F₀ x (ball 0 (if d then q else p)) :=
  Fixed.mass (w.main d) r (ball_subset_ball (show (if d then q else p) ≤ q by
    cases d <;> simp [h])) hx

theorem step (w : Catalogue M Ω κ b D k N p q u t i₀ o₀ L)
    (r : Mesh.Row M Ω k N p q u t b (Subchart.clip (Exact.outer q u t) D) f)
    (h : p ≤ q) (hx : Blend.Prepared (Mesh.outside M u) Ω x)
    {j : ℕ} (hj : j < count k N) :
    let Y := leafFee M Ω κ b D k N p q t L j
    Y true x - Y false x = Book.step k N p q W₀ (F₀ x) j := by
  have he (d : Bool) := Fixed.mass (w.last j hj d) r
    (inter_subset_right.trans (Fan.outer h _)) hx
  dsimp only [leafFee]
  rw [he true,he false,Book.step,Fan.next]
  simp only [Exact.piece,Exact.aperture,ite_true,ite_false,Bool.false_eq_true,add_zero]

end Catalogue

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Layer
end
