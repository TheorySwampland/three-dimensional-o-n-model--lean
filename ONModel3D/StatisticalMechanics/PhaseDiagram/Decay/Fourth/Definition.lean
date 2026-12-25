module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Definition
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Data.Finsupp.Order

/-! The fourth-order deficit of the magnetic windows as a form in two pairs of
variables, summable/average.md, and the laws of its limits under averages over
dyadic scales, summable/average.md and summable/double.md. The averages are taken
along dyadic scales only, and a limit is a multilinear form on windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open MeasureTheory InnerProductSpace
open scoped ContDiff Laplacian

variable {N : ℕ+}

/-- The component `i` summed against a finite window. -/
def field (i : Fin N) (f : Site →₀ ℝ) (σ : SpinConfiguration N) : ℝ :=
  f.sum fun x a => a * (σ x).val i

/-- The two-point form of one component. -/
def green (i : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (f g : Site →₀ ℝ) : ℝ :=
  ∫ σ, field i f σ * field i g σ ∂ν.toMeasure

/-- `a(fg;hk)` for two orthogonal components. -/
def cross (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (f g h k : Site →₀ ℝ) : ℝ :=
  green i ν f g * green i ν h k -
    ∫ σ, field i f σ * field i g σ * (field j h σ * field j k σ) ∂ν.toMeasure

/-- `S(f,g;h,k)`, symmetric in each pair and under exchange of the pairs. -/
def form (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (f g h k : Site →₀ ℝ) : ℝ :=
  (cross i j ν f h g k + cross i j ν f k g h) / 2

/-- The physical space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A form in four windows of the physical space. -/
abbrev Form := (Space → ℝ) →ₗ[ℝ] (Space → ℝ) →ₗ[ℝ] (Space → ℝ) →ₗ[ℝ] (Space → ℝ) →ₗ[ℝ] ℝ

/-- A bounded function of bounded support. -/
def Window (f : Space → ℝ) : Prop := ∃ K C : ℝ, ∀ x, |f x| ≤ C ∧ (K < ‖x‖ → f x = 0)

/-- A smooth function of compact support. -/
structure Smooth (f : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

/-- The dyadic point `a / 2 ^ m`. -/
def dyadic (m : ℕ) (a : Fin 3 → ℤ) : Space := WithLp.toLp 2 fun i => (a i : ℝ) / 2^m

/-- The symmetries and the positivity of the deficit in two pairs of variables. -/
structure Positive (S : Form) : Prop where
  swap : ∀ f g h k, S f g h k = S g f h k
  pair : ∀ f g h k, S f g h k = S h k f g
  nonneg : ∀ f h k, Window f → Window h → Window k → (∀ x, 0 ≤ h x) → (∀ x, 0 ≤ k x) →
    0 ≤ S f f h k

/-- The laws of a homogeneous limit which do not involve the Laplacian. -/
structure Homogeneous (S : Form) : Prop extends Positive S where
  bound : ∀ (n : ℕ) (f : Space → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    (∀ x, f x ≠ 0 → ∀ i, |x i| ≤ 2^n) → S f f f f ≤ 1024^n
  shift : ∀ (m : ℕ) (a : Fin 3 → ℤ) (f g h k : Space → ℝ),
    Window f → Window g → Window h → Window k →
    S (fun x => f (x + dyadic m a)) (fun x => g (x + dyadic m a))
      (fun x => h (x + dyadic m a)) (fun x => k (x + dyadic m a)) = S f g h k
  scale : ∀ f g h k : Space → ℝ, Window f → Window g → Window h → Window k →
    S (fun x => f ((1/2:ℝ) • x)) (fun x => g ((1/2:ℝ) • x))
      (fun x => h ((1/2:ℝ) • x)) (fun x => k ((1/2:ℝ) • x)) = 1024 * S f g h k

/-- The normals of the coordinate planes and of the face diagonal planes. -/
def IsNormal (v : Fin 3 → ℤ) : Prop := (∀ i, |v i| ≤ 1) ∧ v ≠ 0 ∧ ∃ i, v i = 0

/-- The height of a point along a normal. -/
def height (v : Fin 3 → ℤ) (x : Space) : ℝ := ∑ i, (v i : ℝ) * x i

/-- One window with a Laplacian, separated by a coordinate plane or a face
diagonal plane from the other three, one of which carries a second Laplacian. -/
def Lone (S : Form) : Prop :=
  ∀ (v : Fin 3 → ℤ) (a b : ℝ), IsNormal v → a < b →
    ∀ p q h k : Space → ℝ, Smooth p → Smooth q → Window h → Window k →
    (∀ x, p x ≠ 0 → b ≤ height v x) → (∀ x, q x ≠ 0 → height v x ≤ a) →
    (∀ x, h x ≠ 0 → height v x ≤ a) → (∀ x, k x ≠ 0 → height v x ≤ a) →
    S (Δ p) (Δ q) h k = 0 ∧ S (Δ p) h (Δ q) k = 0

/-- Two windows near the origin and two windows of size `2 ^ (-m)` near `a`, one
Laplacian in each pair. The last factor is the gain of the distant prediction. -/
def Near (S : Form) : Prop :=
  ∀ p g : Space → ℝ, Smooth p → Window g → (∀ x, p x ≠ 0 → ‖x‖ ≤ 1/8) →
    (∀ x, g x ≠ 0 → ‖x‖ ≤ 1/8) → ∀ A : ℝ, ∃ C : ℝ, ∀ (m : ℕ) (a : Space), 4 ≤ m →
    1 ≤ ‖a‖ → ‖a‖ ≤ A → ∀ q k : Space → ℝ, Smooth q → (∀ x, |q x| ≤ 1) →
    (∀ x, |(Δ q) x| ≤ 4^m) → (∀ x, q x ≠ 0 → ‖x - a‖ ≤ (1/2)^m) → Window k →
    (∀ x, |k x| ≤ 1) → (∀ x, k x ≠ 0 → ‖x - a‖ ≤ (1/2)^m) →
    |S (Δ p) g (Δ q) k| ≤ C * (1/8)^m * Real.sqrt ((1/2)^m)

/-- The two Laplacians of different pairs at the origin and off the origin. -/
def Outer (S : Form) : Prop :=
  ∀ p q u k : Space → ℝ, Smooth p → Smooth q → Smooth u → Smooth k →
    (∀ x, p x ≠ 0 → ‖x‖ ≤ 1/8) → (∀ x, q x ≠ 0 → ‖x‖ ≤ 1/8) →
    (∀ x, u x ≠ 0 → 1 ≤ ‖x‖) → (∀ x, k x ≠ 0 → 1 ≤ ‖x‖) → S (Δ p) (Δ q) (Δ u) k = 0

/-- The two Laplacians of the pair near the origin only meet at one point. -/
def Local (S : Form) : Prop :=
  ∀ p q h k : Space → ℝ, Smooth p → Smooth q → Smooth h → Smooth k →
    (∀ x, p x ≠ 0 → ‖x‖ ≤ 1/8) → (∀ x, q x ≠ 0 → ‖x‖ ≤ 1/8) →
    Disjoint (tsupport p) (tsupport q) →
    (∀ x, h x ≠ 0 → 1 ≤ ‖x‖) → (∀ x, k x ≠ 0 → 1 ≤ ‖x‖) → S (Δ p) (Δ q) h k = 0

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
