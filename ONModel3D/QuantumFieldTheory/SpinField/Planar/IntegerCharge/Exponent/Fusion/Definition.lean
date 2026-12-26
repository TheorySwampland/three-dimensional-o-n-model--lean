module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Definition

/-!
# The charge-two field obtained by splitting points

A word has n ordinary magnetic insertions and m fused insertions, of either sign.
The two lists share one separated configuration. No value on a diagonal is used.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open scoped ComplexConjugate Topology

/-- The two signs are complex conjugates. -/
inductive Sign where
  | plus
  | minus

/-- Conjugate an insertion by reversing its sign. -/
def Sign.flip : Sign → Sign
  | .plus => .minus
  | .minus => .plus

/-- Unit charge before multiplication by the number of spins in the insertion. -/
def Sign.charge : Sign → ℤ
  | .plus => 1
  | .minus => -1

/-- Use the complex spin for plus and its conjugate for minus. -/
def Sign.eval (q : Sign) (z : ℂ) : ℂ :=
  match q with
  | .plus => z
  | .minus => conj z

/-- Ordinary spin positions x and charge-two centers y can be interleaved in time. -/
structure Word where
  /-- Number of ordinary spins. -/
  n : ℕ
  /-- Number of fused pairs. -/
  m : ℕ
  /-- Signs of ordinary spins. -/
  p : Fin n → Sign
  /-- Common sign within each pair. -/
  q : Fin m → Sign
  /-- Positions of ordinary spins. -/
  x : Config 2 n
  /-- Centers of the pairs. -/
  y : Config 2 m

/-- A single mixed correlation for all numbers of ordinary and fused insertions. -/
abbrev Kernel : Type := Word → ℂ

/-- No two centers or ordinary positions coincide. -/
def Word.Separated (w : Word) : Prop := Function.Injective (Fin.append w.x w.y)

/-- Separated positions on the open positive side of the time-zero plane. -/
def Word.Positive (w : Word) : Prop :=
  w.Separated ∧ (∀ i, 0 < w.x i 0) ∧ (∀ j, 0 < w.y j 0)

/-- Ordinary magnetic insertions only. -/
def spinWord {n : ℕ} (p : Fin n → Sign) (x : Config 2 n) : Word :=
  ⟨n, 0, p, Fin.elim0, x, Fin.elim0⟩

/-- Away from coincidences the ordinary entries must represent the moments of μ. -/
def ReadsSpin (μ : FieldLaw 2) (K : Kernel) : Prop :=
  ∀ (n : ℕ) (p : Fin n → Sign) (f : Fin n → RealTest),
    (∀ i, HasCompactSupport ⇑(f i)) →
    (Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) →
      let moment := fun ω : Field 2 => ∏ i, (p i).eval (magnetic ω (f i))
      let readout := fun x : Config 2 n => K (spinWord p x) * ∏ i, (f i (x i) : ℂ)
      Integrable moment μ.toMeasure ∧ Integrable readout ∧
        (∫ ω, moment ω ∂μ.toMeasure) = ∫ x, readout x

/-- Replace each fused entry by two spins of its sign, at y and y+h. -/
def Word.split (w : Word) (h : Config 2 w.m) : Word :=
  spinWord (Fin.append (Fin.append w.p w.q) w.q)
    (Fin.append (Fin.append w.x w.y) (w.y + h))

/-- The product of the powers of the Euclidean splitting lengths. -/
def weight {m : ℕ} (α : ℝ) (h : Config 2 m) : ℝ :=
  ∏ j, radius (h j) ^ (-α)

/-- Each displacement is nonzero and tends to zero at its own rate. -/
def shrinking (m : ℕ) : Filter (Config 2 m) :=
  𝓝[{h : Config 2 m | ∀ j, h j ≠ 0}] 0

/-- All derivatives are taken in the centers, with the splitting vectors held fixed. -/
def SmoothFusion (K : Kernel) (α : ℝ) : Prop :=
  ∀ (n m : ℕ) (p : Fin n → Sign) (q : Fin m → Sign)
    (D : Set (Config 2 n × Config 2 m)), IsCompact D →
    let word := fun u : Config 2 n × Config 2 m => Word.mk n m p q u.1 u.2
    (∀ u ∈ D, (word u).Separated) → ∀ k : ℕ,
      TendstoUniformlyOn
        (fun h : Config 2 m =>
          iteratedFDeriv ℝ k (fun u => (weight α h : ℂ) * K ((word u).split h)))
        (iteratedFDeriv ℝ k (K ∘ word)) (shrinking m) D

/-- Reflect the first word across the time-zero plane and conjugate its labels. -/
def gram (K : Kernel) (u v : Word) : ℂ :=
  K ⟨u.n + v.n, u.m + v.m, Fin.append (Sign.flip ∘ u.p) v.p,
    Fin.append (Sign.flip ∘ u.q) v.q, Fin.append (timeReflectionN 2 u.x) v.x,
    Fin.append (timeReflectionN 2 u.y) v.y⟩

/-- The Gram matrix of every finite family of words is positive semidefinite. -/
def Positive (K : Kernel) : Prop :=
  ∀ (l : ℕ) (w : Fin l → Word) (c : Fin l → ℂ), (∀ i, (w i).Positive) →
    let s := ∑ i, ∑ j, conj (c i) * c j * gram K (w i) (w j)
    s.im = 0 ∧ 0 ≤ s.re

/-- The squared reflection norm of the difference tends to zero.
Every individual word has a nonzero limiting vector. -/
def StrongFusion (K : Kernel) (α : ℝ) : Prop :=
  ∀ w : Word, w.Positive → 0 < (gram K w w).re ∧
    Tendsto (fun h : Config 2 w.m =>
      let v := w.split h
      let a : ℂ := weight α h
      a ^ 2 * gram K v v - a * (gram K v w + gram K w v) + gram K w w)
      (shrinking w.m) (𝓝 0)

/-- All mixed words are read by one analytic family. Euclidean invariance
transports the joint reflection form to any affine plane. -/
structure IsFusion (μ : FieldLaw 2) (Δ α c : ℝ) (K : Kernel) : Prop where
  spin : ReadsSpin μ K
  analytic : ∀ w : Word, w.Separated →
    AnalyticAt ℝ (fun u : Config 2 w.n × Config 2 w.m =>
      K ⟨w.n, w.m, w.p, w.q, u.1, u.2⟩) (w.x, w.y)
  neutral : ∀ w : Word, w.Separated →
    (∑ i, (w.p i).charge) + 2 * (∑ j, (w.q j).charge) ≠ 0 → K w = 0
  permutation : ∀ w : Word, w.Separated → ∀ π : Equiv.Perm (Fin w.n),
    ∀ τ : Equiv.Perm (Fin w.m),
      K ⟨w.n, w.m, w.p ∘ π, w.q ∘ τ, w.x ∘ π, w.y ∘ τ⟩ = K w
  conjugate : ∀ w : Word, w.Separated →
    K ⟨w.n, w.m, Sign.flip ∘ w.p, Sign.flip ∘ w.q, w.x, w.y⟩ = conj (K w)
  euclidean : ∀ w : Word, w.Separated → ∀ Q : Matrix (Fin 3) (Fin 3) ℝ,
    Q.transpose * Q = 1 → ∀ b : Point 2,
    K ⟨w.n, w.m, w.p, w.q, fun i => Q.mulVec (w.x i) + b,
      fun j => Q.mulVec (w.y j) + b⟩ = K w
  scaling : ∀ w : Word, w.Separated → ∀ t : ℝ, 0 < t →
    K ⟨w.n, w.m, w.p, w.q, t • w.x, t • w.y⟩ =
      (↑(t ^ (-(w.n * Δ + w.m * (2 * Δ + α)))) : ℂ) * K w
  covariance : ∀ x y : Point 2, x ≠ y →
    K ⟨0, 2, Fin.elim0, ![.plus, .minus], Fin.elim0, ![x, y]⟩ =
      ↑(c * radius (x - y) ^ (-2 * (2 * Δ + α)))
  smooth : SmoothFusion K α
  positive : Positive K
  strong : StrongFusion K α

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion
end
