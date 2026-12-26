module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! Index spin readings by the two multisets of physical positions. This
keeps the two signs separate without choosing an ordering of their legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic

open Critical Critical.Interaction Scaling NonGaussian Filter QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom
open scoped Topology ComplexConjugate

abbrev Marks := Multiset (Point 2) × Multiset (Point 2)
abbrev Spin := Marks → ℂ

def mark (q : Sign) (x : Point 2) : Marks :=
  match q with
  | .plus => ({x}, 0)
  | .minus => (0, {x})

def tags {n : ℕ} (p : Fin n → Sign) (x : Config 2 n) : Marks :=
  ∑ i, mark (p i) (x i)

def support (u : Marks) : Multiset (Point 2) := u.1 + u.2

def move (f : Point 2 → Point 2) (u : Marks) : Marks := (u.1.map f, u.2.map f)

def reflected (u : Marks) := (move (QFTInfra.OsterwalderSchraderAxiom.timeReflection 2) u).swap

def emit (w : Word) (h : Config 2 w.m) : Marks :=
  tags w.p w.x + tags w.q w.y + tags w.q (w.y + h)

def read (A : Spin) (α : ℝ) (w : Word) (h : Config 2 w.m) : ℂ :=
  (weight α h : ℂ) * A (emit w h)

def PairLimit (A : Spin) (α : ℝ) (K : Kernel) : Prop :=
  ∀ w : Word, w.Separated → Tendsto (read A α w) (shrinking w.m) (𝓝 (K w))

def meetWord (u v : Word) : Word :=
  ⟨u.n + v.n, u.m + v.m, Fin.append (Sign.flip ∘ u.p) v.p,
    Fin.append (Sign.flip ∘ u.q) v.q, Fin.append (QFTInfra.OsterwalderSchraderAxiom.timeReflectionN 2 u.x) v.x,
    Fin.append (QFTInfra.OsterwalderSchraderAxiom.timeReflectionN 2 u.y) v.y⟩

def mixed (A : Spin) (α : ℝ) (u v : Word)
    (h : Config 2 u.m) (k : Config 2 v.m) :=
  (weight α h : ℂ) * weight α k * A (reflected (emit u h) + emit v k)

def SpinPositive (A : Spin) : Prop :=
  ∀ (l : ℕ) (u : Fin l → Marks) (c : Fin l → ℂ),
    (∀ i, (support (u i)).Nodup ∧ ∀ x ∈ support (u i), 0 < x 0) →
    let s := ∑ i, ∑ j, conj (c i) * c j * A (reflected (u i) + u j)
    s.im = 0 ∧ 0 ≤ s.re

def Nonvanishing (A : Spin) (α : ℝ) : Prop :=
  ∀ w : Word, w.Positive → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ h in shrinking w.m, c ≤ (mixed A α w w h h).re

structure SpinRule (A : Spin) (Δ : ℝ) : Prop where
  neutral : ∀ u, (support u).Nodup → u.1.card ≠ u.2.card → A u = 0
  conjugate : ∀ u, (support u).Nodup → A u.swap = conj (A u)
  euclidean : ∀ u, (support u).Nodup → ∀ Q : Matrix (Fin 3) (Fin 3) ℝ,
    Q.transpose * Q = 1 → ∀ b, A (move (fun x => Q.mulVec x + b) u) = A u
  scaling : ∀ u, (support u).Nodup → ∀ t : ℝ, 0 < t →
    A (move (fun x => t • x) u) = ↑(t ^ (-((support u).card * Δ))) * A u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic
end
