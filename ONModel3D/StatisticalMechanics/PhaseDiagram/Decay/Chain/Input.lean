module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Definition

/-! The statements exchanged between the parts of the module `Chain`. They hold for
every boundary state with the Newton limit along all radii.

The three rewritten steps of the survey are used in the following form. A word is
harmonic in every ordinary label away from the other labels, `Null`: the label is moved
to one side of the remaining ones by the reflection semigroups of the coordinate and
face diagonal planes, on which the pairing is a combination of decaying exponentials.
Two ordinary labels taken at a double label, or one at an ordinary label, give a local
observable whose scale is arbitrary, so the distant two-block estimate makes it a
constant, `Constant`. This replaces the residue lemma for many labels. A label taken at a
double label of the same sign is null, `Exclude`, by the zeros of the generating
polynomial with independent sources in front of the two double labels. The inequality of
tensor/star.md, `Star`, needs no source near the double labels other than positive
windows at a small fixed distance. The induction uses that the residue of a double label
minus the ordinary label has reflected norm zero, `Rigid`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+}

/-- The ordinary field is asymptotically Gaussian with the Newton kernel along all radii. -/
structure IsFree (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  newton : Tensor.IsNewtonian i j ν fun n => n
  wick : Tensor.IsWick i j ν fun n => n

/-- The sum of the absolute coefficients of a label. -/
def Atom.weight : Atom → ℝ
  | .pole _ _ => 1
  | .wave _ w => w.sum fun _ a => |a|

/-- Labels in the box of radius `L * R` at mutual distance at least `δ * R`. -/
structure Spread (δ L C : ℝ) (R : ℕ) (W : List Atom) : Prop where
  bounded : ∀ a ∈ W, a.weight ≤ C ∧ ∀ x ∈ a.region, ‖x‖ ≤ L * R
  apart : W.Pairwise fun a b => ∀ x ∈ a.region, ∀ y ∈ b.region, δ * R ≤ dist x y

/-- The amplitude of the second charge decreases with every exponent above one. -/
def Regular (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ ρ : ℝ, 1 < ρ → ∃ (C : ℝ) (R₀ : ℕ), ∀ R : ℕ, R₀ ≤ R → IsRecord (double i j ν) ρ C R

/-- Words of separated labels are bounded. -/
def Bounded (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (n : ℕ) (δ L C : ℝ), 0 < δ → ∃ (M : ℝ) (R₀ : ℕ), ∀ R : ℕ, R₀ ≤ R → ∀ W : List Atom,
    W.length ≤ n → Spread δ L C R W → |mean i j ν R W| ≤ M

/-- A word is harmonic in every ordinary label away from the other labels. -/
def Null (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (W : List Piece) (s : Bool) (L : ℕ) (φ : Space → ℝ),
    Clear W → ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 L →
    (∀ a ∈ W, Disjoint (tsupport φ) a.region) →
      Tendsto (read i j ν (.wave s L (laplacian φ) :: W)) atTop (𝓝 0)

/-- A radial density of mass one in an annulus, minus the Laplacian of the Newton potential
cut off near its pole. -/
def collar (ε : ℝ) (x : Space) : ℝ :=
  -(4 * Real.pi)⁻¹ * laplacian (fun y => (1 - cap ε y) * ‖y‖⁻¹) x

/-- An ordinary label at a point is its average over a small collar, if on one axis the
point is separated from the word. -/
def Mean (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (W : List Piece) (s : Bool) (L : ℕ) (u : Space) (ε : ℝ), 0 < ε → ‖u‖ + 2 * ε < L → Clear W →
    (∃ a : Fin 3, ∀ b ∈ W, ∀ p ∈ b.region, 4 * ε < |u a - p a|) →
      Tendsto (fun R => read i j ν (.spot s u :: W) R -
        read i j ν (.wave s L (fun x => collar ε (x - u)) :: W) R) atTop (𝓝 0)

/-- A finite real combination of words. The empty word is the constant. -/
def combination (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (T : List (ℝ × List Atom)) (σ : SpinConfiguration N) : ℂ :=
  (T.map fun t => (t.1 : ℂ) * value i j ν R t.2 σ).sum

/-- A point `p` apart from a word: the balls `c k` contain the word, and on one of the
coordinate axes the shadow of `p` is far from all the others. -/
def Free (p : Space) (r : ℝ) (W : List Piece) : Prop :=
  ∃ (n : ℕ) (c : Fin n → Space), IsCluster c r W ∧ (∀ k, Apart r p (c k)) ∧
    ∃ a : Fin 3, ∀ k, 4 * r < |p a - c k a|

/-- Two ordinary labels at a double label, and one at an ordinary label, are constants. -/
structure Constant (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  double : ∀ (W : List Piece) (p : Space) (r ε ε' : ℝ) (s s' t : Bool) (L : ℕ),
    0 < ε → 4 * ε ≤ ε' → 2 * ε' ≤ r → Free p r W → Clear W → ‖p‖ + r < L →
      Tendsto (fun R => read i j ν (.well s L ε p :: .well s' L ε' p :: .pole t p :: W) R -
        (if s = !t ∧ s' = !t then 2 * coefficient i j ν R else 0) * read i j ν W R)
        atTop (𝓝 0)
  single : ∀ (W : List Piece) (p : Space) (r ε : ℝ) (s t : Bool) (L : ℕ),
    0 < ε → 2 * ε ≤ r → Free p r W → Clear W → ‖p‖ + r < L →
      Tendsto (fun R => read i j ν (.well s L ε p :: .spot t p :: W) R -
        (if s = !t then 1 else 0) * read i j ν W R) atTop (𝓝 0)

/-- What a word contains at one point. -/
inductive Kind where
  /-- A double label. -/
  | double (t : Bool)
  /-- A double label with an ordinary label of sign `s` taken at it. -/
  | residue (s t : Bool)
  /-- An ordinary label. -/
  | single (t : Bool)

/-- The pieces at the point `p`. -/
def Kind.pieces (L : ℕ) (ε : ℝ) (p : Space) : Kind → List Piece
  | .double t => [.pole t p]
  | .residue s t => [.well s L ε p,.pole t p]
  | .single t => [.spot t p]

/-- The word with the given content at finitely many points. -/
def word (L : ℕ) (ε : ℝ) {n : ℕ} (c : Fin n → Space) (κ : Fin n → Kind) : List Piece :=
  (List.finRange n).flatMap fun k => (κ k).pieces L ε (c k)

/-- An ordinary label is the sum of its contractions with the other points. The point `u`
is separated from all of them on one axis, but it may be close to one of them. -/
def Expansion (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (n : ℕ) (c : Fin n → Space) (κ : Fin n → Kind) (s : Bool) (u : Space) (r ε ε' : ℝ) (L : ℕ),
    0 < ε → 4 * ε ≤ ε' → 2 * ε' ≤ r → (∀ k l, k ≠ l → Apart r (c k) (c l)) →
    (∀ k, Apart r u (c k)) →
    (∃ a : Fin 3, ∀ k, 4 * r < |u a - c k a|) → ‖u‖ + r < L → (∀ k, ‖c k‖ + r < L) →
      Tendsto (fun R => read i j ν (.spot s u :: word L ε c κ) R -
        ∑ k, ‖u - c k‖⁻¹ * read i j ν (.well s L ε' (c k) :: word L ε c κ) R) atTop (𝓝 0)

/-- The coefficient has positive bounds. -/
def Positive (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ ∀ᶠ R : ℕ in atTop, a ≤ coefficient i j ν R ∧ coefficient i j ν R ≤ b

/-- An ordinary label taken at a double label of the same sign gives zero. -/
def Exclude (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (W : List Piece) (p : Space) (r ε : ℝ) (s : Bool) (L : ℕ),
    0 < ε → 2 * ε ≤ r → Free p r W → Clear W → ‖p‖ + r < L →
      Tendsto (read i j ν (.well s L ε p :: .pole s p :: W)) atTop (𝓝 0)

/-- An ordinary label taken at the double label of sign `s` at `p`. -/
def taken (s : Bool) (L : ℕ) (ε : ℝ) (p : Space) : List Piece :=
  [.well (!s) L ε p,.pole s p]

/-- The points are pairwise apart, and each of them has an axis on which its shadow differs from
those of all the others. Points with different shadows on one common axis are of this kind. -/
def Generic (r : ℝ) (p : Space) {m : ℕ} (q : Fin m → Space) : Prop :=
  (∀ k, Apart r p (q k)) ∧ (∀ k l, k ≠ l → Apart r (q k) (q l)) ∧
    (∃ a : Fin 3, ∀ k, p a ≠ q k a) ∧ ∀ k, ∃ a : Fin 3, q k a ≠ p a ∧ ∀ l, l ≠ k → q k a ≠ q l a

/-- The form of tensor/star.md, one positive double label at `p` and negative ones at `q`. -/
def star (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L : ℕ) (ε : ℝ)
    (p : Space) {m : ℕ} (q : Fin m → Space) (ω : Fin m → ℝ) (R : ℕ) : ℝ :=
  let α := coefficient i j ν R
  let S := ∑ k, ω k * ‖p - q k‖⁻¹
  4 * α * S ^ 2 -
    2 / α * S * ∑ k, ω k * read i j ν (taken true L ε p ++ taken false L ε (q k)) R +
    (∑ k, ω k ^ 2 * read i j ν [.pole true p,.pole false (q k)] R) / α +
    (∑ k, ∑ l, if k < l then ω k * ω l * read i j ν
      (.pole true p :: (taken false L ε (q k) ++ taken false L ε (q l))) R else 0) / α ^ 2

/-- The inequality of tensor/star.md for real weights of any sign. -/
def Star (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (m : ℕ) (p : Space) (q : Fin m → Space) (ω : Fin m → ℝ) (r ε : ℝ) (L : ℕ),
    0 < ε → 2 * ε ≤ r → Generic r p q → ‖p‖ + r < L → (∀ k, ‖q k‖ + r < L) →
      ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop, star i j ν L ε p q ω R ≤ η

/-- The case of two double labels of `Exclude`. -/
def ExcludePair (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (p q : Space) (r ε : ℝ) (L : ℕ), 0 < ε → 2 * ε ≤ r → Apart r p q → ‖p‖ + r < L →
    ‖q‖ + r < L → Tendsto (read i j ν
      [.well true L ε p,.pole true p,.well false L ε q,.pole false q]) atTop (𝓝 0)

/-- The upper bound of `Rigid` for a displacement along a coordinate axis. -/
def RigidAxis (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (p : Space) (a : Fin 3) (t r ε : ℝ) (L : ℕ), 0 < ε → 2 * ε ≤ r → 4 * r < t →
    ‖p‖ + t + r < L → ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop,
      read i j ν (taken true L ε p ++ taken false L ε (p + EuclideanSpace.single a t)) R ≤
        4 * coefficient i j ν R ^ 2 * t⁻¹ + η

/-- The two-point function of the residues is that of the ordinary labels,
tensor/endpoint.md (1). -/
def Rigid (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (p q : Space) (r ε : ℝ) (L : ℕ), 0 < ε → 2 * ε ≤ r → Apart r p q → ‖p‖ + r < L → ‖q‖ + r < L →
      Tendsto (fun R => read i j ν (taken true L ε p ++ taken false L ε q) R -
        4 * coefficient i j ν R ^ 2 * ‖p - q‖⁻¹) atTop (𝓝 0)

/-- The reflected square of an observable in the plane at height `k` of the normal `n`. -/
def echo (ν : ProbabilityMeasure (SpinConfiguration N)) (n : Normal) (k : ℤ)
    (O : SpinConfiguration N → ℂ) : ℝ :=
  ∫ σ, (O σ * conj (O (σ ∘ n.mirror k))).re ∂ν.toMeasure

/-- The observable `O` of the sites `A`, times its own mirror image and times a word of
at most `n` labels separated from both, has a mean at most `M`. All distances are at least
`κ * R`, everything is in the box of radius `Λ * R`. -/
def Held (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (κ Λ C : ℝ) (n R : ℕ)
    (A : Finset Site) (O : SpinConfiguration N → ℂ) (M : ℝ) : Prop :=
  ∀ (m : Normal) (k : ℤ) (V : List Atom), |(k:ℝ)| ≤ Λ * R →
    ((∀ x ∈ A, (m.ht x : ℝ) + κ * R ≤ k) ∨ ∀ x ∈ A, (k:ℝ) + κ * R ≤ m.ht x) →
    V.length ≤ n → Spread κ Λ C R V →
    (∀ a ∈ V, ∀ x ∈ a.region, ∀ y ∈ A, κ * R ≤ dist x y ∧ κ * R ≤ dist x (m.mirror k y)) →
      |(∫ σ, O σ * conj (O (σ ∘ m.mirror k)) * value i j ν R V σ ∂ν.toMeasure).re| ≤ M

/-- The slab principle. The observable `O` is read in the slab `|x a - c| ≤ δ * R` and the
word `W` outside the slab of twice the width. If on a second axis `b` the reflected square of
`O` in one plane next to it is small, then the pairing with `W` is small. The constant `ζ`
depends on `O` only through the bounds `M`, so it is uniform in families. For combinations of
words the bounds are supplied by `Bounded`, see `SlabWord`. -/
def Slab (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (n : ℕ) (δ κ L C : ℝ) (M : ℕ → ℝ) (η : ℝ), 0 < κ → κ ≤ δ → 0 < η →
    ∃ (ζ : ℝ) (Λ R₀ : ℕ), 0 < ζ ∧ ∀ R : ℕ, R₀ ≤ R →
      ∀ (A : Finset Site) (O : SpinConfiguration N → ℂ) (W : List Atom) (a b : Fin 3) (c : ℝ)
        (k : ℤ), a ≠ b → Continuous O → (∀ σ τ, Set.EqOn σ τ A → O σ = O τ) →
        |c| ≤ L → (∀ x ∈ A, ‖x‖ ≤ L * R ∧ |x a - c * R| ≤ δ * R) →
        W.length ≤ n → Spread κ L C R W → (∀ d ∈ W, ∀ x ∈ d.region, 2 * δ * R ≤ |x a - c * R|) →
        (∀ l ≤ Λ, Held i j ν (κ / 8) l C (2 * n) R A O (M l)) →
        |(k:ℝ)| ≤ 2 * L * R → ((∀ x ∈ A, 2 * x b ≤ k) ∨ ∀ x ∈ A, k ≤ 2 * x b) →
        echo ν (.axis b) k O ≤ ζ →
          |(∫ σ, O σ * value i j ν R W σ ∂ν.toMeasure).re| ≤ η

/-- The slab principle for finite real combinations of words of separated labels, the empty
word included. -/
def SlabWord (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (n : ℕ) (δ κ L C η : ℝ), 0 < κ → κ ≤ δ → 0 < η →
    ∃ (ζ : ℝ) (R₀ : ℕ), 0 < ζ ∧ ∀ R : ℕ, R₀ ≤ R →
      ∀ (T : List (ℝ × List Atom)) (W : List Atom) (a b : Fin 3) (c : ℝ) (k : ℤ), a ≠ b →
        T.length ≤ n → (∀ t ∈ T, |t.1| ≤ C ∧ t.2.length ≤ n ∧ Spread κ L C R t.2 ∧
          ∀ d ∈ t.2, ∀ x ∈ d.region, |x a - c * R| ≤ δ * R) →
        |c| ≤ L → W.length ≤ n → Spread κ L C R W →
        (∀ d ∈ W, ∀ x ∈ d.region, 2 * δ * R ≤ |x a - c * R|) → |(k:ℝ)| ≤ 2 * L * R →
        ((∀ t ∈ T, ∀ d ∈ t.2, ∀ x ∈ d.region, 2 * x b ≤ k) ∨
          ∀ t ∈ T, ∀ d ∈ t.2, ∀ x ∈ d.region, k ≤ 2 * x b) →
        echo ν (.axis b) k (combination i j ν R T) ≤ ζ →
          |(∫ σ, combination i j ν R T σ * value i j ν R W σ ∂ν.toMeasure).re| ≤ η

/-- `Null` uniformly in the word, whose labels are separated from each other and from the
support of the potential. -/
def NullWord (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (n : ℕ) (s : Bool) (L : ℕ) (φ : Space → ℝ) (δ Λ C η : ℝ), ContDiff ℝ 2 φ →
    HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 L → 0 < δ → 0 < η →
      ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ W : List Atom, W.length ≤ n → Spread δ Λ C R W →
        (∀ a ∈ W, ∀ x ∈ a.region, ∀ p ∈ tsupport φ, δ ≤ dist (Tensor.point R x) p) →
          |mean i j ν R ((Piece.wave s L (laplacian φ)).atom R :: W)| ≤ η

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
