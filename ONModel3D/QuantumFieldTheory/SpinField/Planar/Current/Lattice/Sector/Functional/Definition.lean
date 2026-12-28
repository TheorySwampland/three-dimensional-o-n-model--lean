module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Slot

/-!
# A linear functional on words of spins and bonds

The far reflected source of an extremal mirror-odd reading acts on finite
words near the mirror. This file lists the properties of the limiting
functional which force it to vanish. Words are multisets of labelled points,
so the order of the letters plays no role. The mirror is the plane where
the first coordinate vanishes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional

open QFTInfra.Foundation
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound (Base)
open scoped Topology

/-- A real spin component or a positive bond, at one point. -/
abbrev Letter : Type := Base × Point 2

abbrev Word : Type := Multiset Letter

/-- The word with prescribed labels and positions. -/
def word {n : ℕ} (l : Fin n → Base) (y : Config 2 n) : Word :=
  Finset.univ.val.map fun i => (l i, y i)

/-- No two letters share a position. -/
def Separated (w : Word) : Prop := (w.map Prod.snd).Nodup

def shift (x : Point 2) (w : Word) : Word := w.map fun a => (a.1, a.2 + x)

/-- Reflection of the first coordinate. -/
def mirror (p : Point 2) : Point 2 := Function.update p 0 (-(p 0))

/-- Reflection of the positions. The sign of a normal bond is kept apart. -/
def flip (w : Word) : Word := w.map fun a => (a.1, mirror a.2)

/-- One minus sign for each bond normal to the mirror. -/
def normalSign (w : Word) : ℝ := (w.map fun a => if a.1 = .inr 0 then (-1 : ℝ) else 1).prod

/-- Only spins occur. -/
def Magnetic (w : Word) : Prop := ∀ a ∈ w, ∃ i : Fin 2, a.1 = .inl i

/-- The number of spins with one component. -/
def color (j : Fin 2) (w : Word) : ℕ := w.countP fun a => a.1 = .inl j

/-- All points lie strictly in front of the mirror. -/
def Front (w : Word) : Prop := ∀ a ∈ w, 0 < a.2 0

def spinAt (i : Fin 2) (p : Point 2) : Word := {(.inl i, p)}
def bondAt (i : Fin 3) (p : Point 2) : Word := {(.inr i, p)}

/-- Properties of the vacuum means which center the words. -/
structure Mean (E : Word → ℝ) : Prop where
  shift : ∀ w x, Magnetic w → Separated w → E (shift x w) = E w
  flip : ∀ w, Magnetic w → Separated w → E (flip w) = E w
  odd : ∀ w j, Magnetic w → Separated w → Odd (color j w) → E w = 0
  pair : ∀ (i : Fin 2) (p r : Point 2), p ≠ r → E (spinAt i p + spinAt i r) ≠ 0
  dense : ∀ n (l : Fin n → Fin 2), (∀ j, Even (color j (word (.inl ∘ l) 0))) →
    ∀ y : Config 2 n, Function.Injective y → ∀ U ∈ 𝓝 y,
      ∃ x ∈ U, Function.Injective x ∧ E (word (.inl ∘ l) x) ≠ 0

/-- Alternating sum of a function at the points z, z + h, ..., z + k h. -/
def difference (k : ℕ) (h : Point 2) (F : Point 2 → ℝ) (z : Point 2) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * k.choose j * F (z + (j : ℝ) • h)

/-- The four terms of U₁(u) V₁(v) in folded coordinates, times four. -/
def firstFold (D : Word → ℝ) (u v : Point 2) (q : Word) : ℝ :=
  D (spinAt 0 u + spinAt 1 v + q) - D (spinAt 0 u + spinAt 1 (mirror v) + q) +
    D (spinAt 0 (mirror u) + spinAt 1 v + q) - D (spinAt 0 (mirror u) + spinAt 1 (mirror v) + q)

/-- The four terms of V₂(u) U₂(v) in folded coordinates, times four. -/
def secondFold (D : Word → ℝ) (u v : Point 2) (q : Word) : ℝ :=
  D (spinAt 0 (mirror u) + spinAt 1 v + q) + D (spinAt 0 (mirror u) + spinAt 1 (mirror v) + q) -
    D (spinAt 0 u + spinAt 1 v + q) - D (spinAt 0 u + spinAt 1 (mirror v) + q)

/-- The functional of the page, with the decay g of centered even words and
twice the decay q of one spin. Both powers exceed one. -/
structure Source (E D : Word → ℝ) (g q : ℝ) : Prop where
  even_power : 1 < g
  spin_power : 1 < q
  shift : ∀ w x, Separated w → D (shift x w) = D w
  flip : ∀ w, Separated w → D (flip w) = -normalSign w * D w
  /-- Both internal reflections change the sign of the source. -/
  parity : ∀ w j, Magnetic w → Separated w → Even (color j w) → D w = 0
  continuous : ∀ n (l : Fin n → Fin 2),
    ContinuousOn (fun y : Config 2 n => D (word (.inl ∘ l) y)) {y | Function.Injective y}
  /-- One bond and two centered even words, at mutual distances at least d. -/
  three : ∀ P Q, Magnetic P → Magnetic Q → Separated P → Separated Q →
    Even (Multiset.card P) → Even (Multiset.card Q) → ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧
      ∀ (i : Fin 3) (z x y : Point 2) (R d : ℝ), d₀ ≤ d → ‖z‖ ≤ R → ‖x‖ ≤ R → ‖y‖ ≤ R →
        d ≤ dist z x → d ≤ dist z y → d ≤ dist x y →
        |D (bondAt i z + Functional.shift x P + Functional.shift y Q) -
          E P * D (bondAt i z + Functional.shift y Q) -
          E Q * D (bondAt i z + Functional.shift x P)| ≤ C * R ^ 2 * d ^ (-(2 + 2 * g))
  /-- Two centered even words. -/
  two : ∀ P Q, Magnetic P → Magnetic Q → Separated P → Separated Q →
    Even (Multiset.card P) → Even (Multiset.card Q) → ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧
      ∀ (x y : Point 2) (R d : ℝ), d₀ ≤ d → ‖x‖ ≤ R → ‖y‖ ≤ R → d ≤ dist x y →
        |D (Functional.shift x P + Functional.shift y Q) - E P * D (Functional.shift y Q) -
          E Q * D (Functional.shift x P)| ≤ C * R ^ 2 * d ^ (-(2 * g))
  /-- Differences of any order in the position of one bond. Steps below one
  count as one. -/
  bond_difference : ∀ P, Magnetic P → Separated P → Even (Multiset.card P) → ∀ k : ℕ,
    ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (i : Fin 3) (z x h : Point 2) (R d : ℝ), d₀ ≤ d →
      ‖z‖ ≤ R → ‖x‖ ≤ R → d ≤ dist z x → 2 * k * ‖h‖ ≤ d →
        |difference k h (fun z => D (bondAt i z + Functional.shift x P)) z| ≤
          C * R ^ 2 * (max 1 ‖h‖ / d) ^ k * d ^ (-(2 + g))
  /-- The first difference in the position of one of two spins. -/
  spin_difference : ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (x y h : Point 2) (R d : ℝ), d₀ ≤ d →
    ‖x‖ ≤ R → ‖y‖ ≤ R → d ≤ dist x y → 2 * ‖h‖ ≤ d →
      |D (spinAt 0 x + spinAt 1 (y + h)) - D (spinAt 0 x + spinAt 1 y)| ≤
        C * R ^ 2 * (max 1 ‖h‖ / d) * d ^ (-q)
  /-- The source is a positive folded word. -/
  positive : ∀ u v : Point 2, 0 < u 0 → 0 < v 0 → u ≠ v → 0 ≤ firstFold D u v 0
  current : ∀ (i : Fin 3) (p : Point 2), D (bondAt i p) = 0
  overlap_bond : ∀ (z : Point 2) (w : Word), z 0 = 0 → Magnetic w → Separated w → Front w →
    D (bondAt 0 z + w + Functional.flip w) = 0
  overlap_first : ∀ (u v : Point 2) (w : Word), Magnetic w → Front w → 0 < u 0 → 0 < v 0 →
    Separated (spinAt 0 u + spinAt 1 v + w) → firstFold D u v 0 = 0 →
      firstFold D u v (w + Functional.flip w) = 0
  overlap_second : ∀ (u v : Point 2) (w : Word), Magnetic w → Front w → 0 < u 0 → 0 < v 0 →
    Separated (spinAt 0 u + spinAt 1 v + w) → secondFold D u v 0 = 0 →
      secondFold D u v (w + Functional.flip w) = 0
  /-- Rotation of all spins in the box 0 < x₀ < H, |x₁|, |x₂| < 2 ^ N * H, which
  contains p but not its mirror image. The flux through the mirror vanishes,
  the far face is divided into dyadic shells and b bounds the other faces. -/
  ward : ∃ C : ℝ, 0 < C ∧ ∀ (p : Point 2) (H : ℝ) (N : ℕ), 0 < p 0 → 2 * p 0 ≤ H →
    2 * |p 1| ≤ H → 2 * |p 2| ≤ H → ∀ (m : ℕ → ℝ) (b : ℝ),
    let w := spinAt 0 p + spinAt 0 (mirror p)
    (∀ s t, D (bondAt 0 ![0, s, t] + w) = 0) →
    (∀ i ≤ N, ∀ s t, |s| ≤ 2 ^ i * H → |t| ≤ 2 ^ i * H →
      (i = 0 ∨ 2 ^ i * H ≤ 2 * max |s| |t|) → |D (bondAt 0 ![H, s, t] + w)| ≤ m i) →
    (∀ s t r, 0 ≤ s → s ≤ H → |t| ≤ 2 ^ N * H → |r| = 2 ^ N * H →
      |D (bondAt 1 ![s, r, t] + w)| ≤ b ∧ |D (bondAt 2 ![s, t, r] + w)| ≤ b) →
    |D (spinAt 0 (mirror p) + spinAt 1 p)| ≤
      C * (∑ i ∈ Finset.range (N + 1), (2 ^ i * H) ^ 2 * m i + 2 ^ N * H ^ 2 * b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional
end
