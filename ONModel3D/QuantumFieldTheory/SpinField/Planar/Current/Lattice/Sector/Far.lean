module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Price

/-!
# The two odd windows as a far source

The product of two uniform windows with odd color counts changes sign
under each color reflection and under the tangential mirror. The same
holds after reflection in a distant plane.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)
open Displacement.Fold (both pair side window scale top offset M skew)
open Displacement.Posterior (Local)
open Displacement.Report.Projection (turn)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r l h a b : ℕ}

/-- Two windows of radius 3 r with odd color counts, odd in the mirror. -/
def odds (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b r : ℕ) : Observable :=
  both ν (3 * r) (3 * r) (2 * a + 1) (2 * b + 1)

/-- The reflected copy at twice the height h. -/
def far (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b r h : ℕ) : Observable :=
  fun σ => odds ν a b r (σ ∘ axisReflection 2 (2 * h))

theorem side_loc (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l : ℕ) (i : Fin 2) :
    Local (r + l) (side ν r l i) := by
  have hw : Local r (window ν r i) :=
    ⟨.of_continuous (Signal.continuous_field _ _ _), Signal.field_dependsOn _ _ _⟩
  exact hw.translate ((Displacement.Fold.top_mem i).mpr (Displacement.Fold.offset_mem l))

theorem side_odd (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l k : ℕ) (i : Fin 2) :
    Local (r + l) ((side ν r l i) ^ (2 * k + 1)) := by
  rw [pow_succ]
  exact (Displacement.Fold.side_local ν r l k i).mul (side_loc ν r l i)

theorem pair_loc (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a b : ℕ) :
    Local (r + l) (pair ν r l (2 * a + 1) (2 * b + 1)) :=
  (side_odd ν r l a 0).mul (side_odd ν r l b 1)

theorem odds_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b r : ℕ) :
    Local (6 * r) (odds ν a b r) := by
  have h := Displacement.Fold.local_skew ((pair_loc ν (3 * r) (3 * r) a b).add
    (pair_loc ν (3 * r) (3 * r) b a))
  rwa [show 3 * r + 3 * r = 6 * r by ring] at h

theorem far_bounded (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b r h : ℕ) :
    IsBoundedObservable (far ν a b r h) := (odds_local ν a b r).bounded.reindex _

theorem side_turn (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l : ℕ) (i j : Fin 2)
    (σ : SpinConfiguration 2) :
    side ν r l i (turn j σ) = (if i = j then (-1 : ℝ) else 1) * side ν r l i σ :=
  Displacement.Fold.field_reflect j i r _ (QFTInfra.LatticeMaximalCorrelation.translate _ σ)

theorem pair_turn (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a b : ℕ) (j : Fin 2)
    (σ : SpinConfiguration 2) :
    pair ν r l (2 * a + 1) (2 * b + 1) (turn j σ) = -pair ν r l (2 * a + 1) (2 * b + 1) σ := by
  have ho (k : ℕ) : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
  simp only [pair, Pi.mul_apply, Pi.pow_apply, side_turn, mul_pow]
  fin_cases j <;> simp [ho]

theorem odds_turn (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b r : ℕ) (j : Fin 2)
    (σ : SpinConfiguration 2) : odds ν a b r (turn j σ) = -odds ν a b r σ := by
  have hp (c d : ℕ) := pair_turn ν (3 * r) (3 * r) c d j
  have hc (c d : ℕ) : pair ν (3 * r) (3 * r) (2 * c + 1) (2 * d + 1) (turn j σ ∘ M) =
      -pair ν (3 * r) (3 * r) (2 * c + 1) (2 * d + 1) (σ ∘ M) := hp c d (σ ∘ M)
  simp only [odds, both, skew, Displacement.Fold.flip, Pi.sub_apply, Pi.add_apply, hp, hc]
  ring

theorem odds_mirror (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b r : ℕ)
    (σ : SpinConfiguration 2) : odds ν a b r (σ ∘ M) = -odds ν a b r σ :=
  congrFun (Displacement.Fold.flip_skew (pair ν (3 * r) (3 * r) (2 * a + 1) (2 * b + 1) +
    pair ν (3 * r) (3 * r) (2 * b + 1) (2 * a + 1))) σ

theorem odds_negate (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b r : ℕ)
    (σ : SpinConfiguration 2) : odds ν a b r (negate σ) = odds ν a b r σ := by
  rw [negate, odds_turn, odds_turn, neg_neg]

theorem far_turn (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b r h : ℕ) (j : Fin 2)
    (σ : SpinConfiguration 2) : far ν a b r h (turn j σ) = -far ν a b r h σ :=
  odds_turn ν a b r j (σ ∘ axisReflection 2 (2 * h))

theorem far_mirror (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b r h : ℕ)
    (σ : SpinConfiguration 2) : far ν a b r h (σ ∘ M) = -far ν a b r h σ := by
  have he : (σ ∘ M) ∘ axisReflection 2 (2 * h) = (σ ∘ axisReflection 2 (2 * h)) ∘ M :=
    funext fun x => congrArg σ (Displacement.Fold.commute h x).symm
  change odds ν a b r ((σ ∘ M) ∘ axisReflection 2 (2 * h)) = _
  rw [he, odds_mirror]
  rfl

theorem far_negate (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b r h : ℕ)
    (σ : SpinConfiguration 2) : far ν a b r h (negate σ) = far ν a b r h σ := by
  rw [negate, far_turn, far_turn, neg_neg]

/-- The windows belong to the class. -/
theorem odds_test (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b r : ℕ) :
    Test (6 * r) (odds ν a b r) (single 0) :=
  test_single (odds_local ν a b r).bounded (odds_local ν a b r).depends (odds_negate ν a b r)
    (odds_mirror ν a b r)

/-- Radii where the odd windows exceed every multiple of the square of the
ratio, although all smaller differences of radii satisfy the bound. -/
structure Extremal (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b : ℕ) (η : ℝ)
    (r h : ℕ → ℕ) (A : ℕ → ℝ) : Prop where
  positive : 0 < η
  large : ∀ j, j ≤ r j
  distant : ∀ j, j * r j ≤ h j
  amplitude : ∀ j : ℕ, (j : ℝ) ≤ A j
  earlier : ∀ j, Earlier ν (A j) 2 (r j) (r j) (h j) (single 0)
  exceeds : ∀ j, bound (A j) 2 (r j) (h j) η < mirror ν (odds ν a b (r j)) (h j)

theorem exists_extremal (hn : ¬ OddDetection ν) :
    ∃ (a b : ℕ) (η : ℝ) (r h : ℕ → ℕ) (A : ℕ → ℝ), Extremal ν a b η r h A := by
  classical
  unfold OddDetection at hn
  push Not at hn
  obtain ⟨n, η, hη, hn⟩ := hn
  let P (a b j : ℕ) : Prop := ∃ (r h : ℕ) (A : ℝ), j ≤ r ∧ j * r ≤ h ∧ (j : ℝ) ≤ A ∧
    Earlier ν A 2 r r h (single 0) ∧ bound A 2 r h η < mirror ν (odds ν a b r) h
  have hmono {a b i j : ℕ} (hij : i ≤ j) (hp : P a b j) : P a b i := by
    obtain ⟨r, h, A, h₁, h₂, h₃, h₄⟩ := hp
    exact ⟨r, h, A, hij.trans h₁, (Nat.mul_le_mul_right r hij).trans h₂,
      (Nat.cast_le.mpr hij).trans h₃, h₄⟩
  have hall (j : ℕ) : ∃ a ≤ n, ∃ b ≤ n, P a b j := by
    obtain ⟨r, ⟨h, hs, A, hA, he, a, b, ha, hb, hlt⟩, hr⟩ :=
      ((hn j j).and_eventually (eventually_ge_atTop j)).exists
    exact ⟨a, ha, b, hb, r, h, A, hr, hs, hA, he, hlt⟩
  have hfix : ∃ a b, ∀ j, P a b j := by
    by_contra hc
    push Not at hc
    choose f hf using hc
    let J := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).sup fun p => f p.1 p.2
    obtain ⟨a, ha, b, hb, hp⟩ := hall J
    refine hf a b (hmono ?_ hp)
    exact Finset.le_sup (f := fun p : ℕ × ℕ => f p.1 p.2) (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩ : (a, b) ∈ _)
  obtain ⟨a, b, hp⟩ := hfix
  choose r h A h₁ h₂ h₃ h₄ h₅ using hp
  exact ⟨a, b, η, r, h, A, hη, h₁, h₂, h₃, h₄, h₅⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
