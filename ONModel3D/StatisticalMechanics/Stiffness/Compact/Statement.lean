module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPolarization

/-! Spatial compactness of the marked potential of a macroscopic source,
continuity/macro-potential.md, for any number of components. A source is given
by an array bounded by one on a box of the size of the scale R.

The inputs are the moments and the energy of the potential, representatives on a
retained set with a weighted gradient, a lower tail of the two heights and a
summable conditional covariance of the signs. The conclusions compare the
potential in thin slabs with finitely many smooth averages, replace the height
by its mean, and give the Newton potential as the limit of the mean. All constants are
independent of the scale, and of the source inside its class.  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open Filter MeasureTheory
open Color
open Mark (Axes)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology ENNReal

variable {N : ℕ+} (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))

/-- The marked potential of the first colour at zero field. The second colour
is the same object for the axes in the opposite order. -/
def bulk (R : ℕ) (Q : Finset Site) (g : Site → ℝ) (x : Site) (σ : SpinConfiguration N) : ℝ :=
  potential β 0 (amplitude E.p σ) R Q g x

/-- The height of the first colour at zero field. -/
def lift (x : Site) (σ : SpinConfiguration N) : ℝ := height β 0 (amplitude E.p σ) x

/-- The conductance of a bond, summed over its two directions. -/
def conductance (e : LatticeBond) (σ : SpinConfiguration N) : ℝ := Retain.conductance β E σ e

/-- An array bounded by one, read on a set inside a box of radius L R. -/
structure Source (L R : ℕ) (Q : Finset Site) (g : Site → ℝ) : Prop where
  inside : Q ⊆ box (L * R)
  bound : ∀ x, |g x| ≤ 1

/-- A test function read at the points x / R. -/
def sample (R : ℕ) (f : RealTest) (x : Site) : ℝ := f fun i => (x i : ℝ) / R

/-- A test function which vanishes outside the cube of radius M. -/
def Within (M : ℕ) (f : RealTest) : Prop := ∀ x, (∃ i, (M:ℝ) < |(x i : ℝ)|) → f x = 0

/-- The spatial average against a test function supported in the cube of radius M. -/
def average (M R : ℕ) (f : RealTest) (u : Site → ℝ) : ℝ :=
  (∑ x ∈ box (M * R), sample R f x * u x) / (R:ℝ) ^ 3

/-- The sites of a box within distance r of the plane at height s. -/
def slab (n : ℕ) (a : Fin 3) (s r : ℝ) : Finset Site :=
  (box n).filter fun x => |(x a : ℝ) - s| ≤ r

section Input

/-- Moments of every order at a site, continuity/variable.md (1), first part. -/
def Moments : Prop :=
  ∀ L q : ℕ, ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L R Q g → ∀ x,
    AEStronglyMeasurable (bulk β E R Q g x) ν.toMeasure ∧
      Integrable (fun σ => |bulk β E R Q g x σ| ^ q) ν.toMeasure ∧
        ∫ σ, |bulk β E R Q g x σ| ^ q ∂ν.toMeasure ≤ C

/-- The energy of the potential, continuity/variable.md (1), second part. -/
def Energy : Prop :=
  ∀ L : ℕ, ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L R Q g → ∀ F : Finset LatticeBond,
    ∑ e ∈ F, ∫ σ, conductance β E e σ *
      (bulk β E R Q g (target e) σ - bulk β E R Q g e.1 σ) ^ 2 ∂ν.toMeasure ≤ C * R

/-- Representatives of the sites with a weighted gradient, continuity/road.md
(9) and (11). -/
structure Represents (π : SpinConfiguration N → Site → Site)
    (D : LatticeBond → SpinConfiguration N → ℝ) : Prop where
  measurable : ∀ x y, MeasurableSet {σ | π σ x = y}
  measurable_weight : ∀ e, AEStronglyMeasurable (D e) ν.toMeasure
  one_le : ∀ e, ∀ᵐ σ ∂ν.toMeasure, 1 ≤ D e σ
  tail : ∃ c C : ℝ, 0 < c ∧ ∀ x (l : ℕ), ν.toMeasure.real {σ | (l:ℝ) ≤ dist (π σ x) x} ≤
    C * Real.exp (-(c * (l:ℝ) ^ (1/4 : ℝ)))
  weight : ∀ q : ℕ, ∃ C : ℝ, ∀ e,
    Integrable (fun σ => D e σ ^ q) ν.toMeasure ∧ ∫ σ, D e σ ^ q ∂ν.toMeasure ≤ C
  gradient : ∃ C : ℝ, ∀ᵐ σ ∂ν.toMeasure, ∀ u : Site → ℝ,
    ∑' e : LatticeBond, ENNReal.ofReal ((u (π σ (target e)) - u (π σ e.1)) ^ 2 / D e σ) ≤
      ENNReal.ofReal C * Retain.energy β E σ u

/-- A small height of one of the colours has small probability, uniformly in the site. -/
def LowerTail : Prop :=
  ∀ η : ℝ, 0 < η → ∃ t : ℝ, 0 < t ∧ ∀ x,
    ν.toMeasure.real {σ | height β 0 (amplitude E.p σ) x ≤ t ∨
      height β 0 (amplitude E.q σ) x ≤ t} ≤ η

/-- The truncated two-point function of the signs of the first colour is summable in mean. -/
def ShortRange : Prop :=
  ∃ C : ℝ, ∀ x (F : Finset Site),
    ∑ y ∈ F, ∫ σ, |covariance β 0 (amplitude E.p σ) x y| ∂ν.toMeasure ≤ C

end Input

section Output

/-- The potential read at the representatives has local gradients of every order
below two in the scale R. -/
def SlopeBound (π : SpinConfiguration N → Site → Site) : Prop :=
  ∀ (L M : ℕ) (p : ℝ), 1 ≤ p → p < 2 → ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L R Q g →
    (∑ x ∈ box (M * R), ∑ i : Fin 3, ∫ σ, (R * |bulk β E R Q g (π σ (x + Pi.single i 1)) σ -
      bulk β E R Q g (π σ x) σ|) ^ p ∂ν.toMeasure) / (R:ℝ) ^ 3 ≤ C

/-- Reading at the representatives does not change the limits in any finite
order. -/
def SameLimit (π : SpinConfiguration N → Site → Site) : Prop :=
  ∀ L M q : ℕ, 1 ≤ q → ∀ η : ℝ, 0 < η → ∀ᶠ R : ℕ in atTop, ∀ Q g, Source L R Q g →
    (∑ x ∈ box (M * R), ∫ σ, |bulk β E R Q g (π σ x) σ - bulk β E R Q g x σ| ^ q
      ∂ν.toMeasure) / (R:ℝ) ^ 3 ≤ η

/-- In a slab of relative thickness ε the potential changes little under a
displacement of relative size κ, uniformly in the position of the slab,
continuity/scalar-variance/slice.md (8). -/
def SlabTrace : Prop :=
  ∀ L M q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧ ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 →
    ∀ᶠ R : ℕ in atTop, ∀ Q g, Source L R Q g → ∀ (a : Fin 3) (s : ℝ) (k : Site),
      (∀ i, |(k i : ℝ)| ≤ κ * R) →
        (∑ x ∈ slab (M * R) a s (ε * R),
          ∫ σ, |bulk β E R Q g (x + k) σ - bulk β E R Q g x σ| ^ q ∂ν.toMeasure) / (R:ℝ) ^ 3 ≤
            C * ε * κ ^ ((1:ℝ)/16)

/-- Finitely many smooth functions h with sum one on the cube of radius M, each
with a smooth density ψ of mass one at distance at most κ. -/
structure Partition (κ : ℝ) (M : ℕ) {n : ℕ} (h ψ : Fin n → RealTest) : Prop where
  nonneg : ∀ j x, 0 ≤ h j x
  sum_one : ∀ x, (∀ i, |(x i : ℝ)| ≤ (M:ℝ)) → ∑ j, h j x = 1
  within : ∀ j, Within (M + 1) (h j)
  nonneg_density : ∀ j x, 0 ≤ ψ j x
  density_le : ∀ j x, ψ j x ≤ 8 / κ ^ 3
  mass : ∀ j, ∫ x, ψ j x = 1
  within_density : ∀ j, Within (M + 1) (ψ j)
  near : ∀ j x y, h j x ≠ 0 → ψ j y ≠ 0 → ∀ i, |x i - y i| ≤ κ

/-- The finite rank approximation of an array by the averages of a partition. -/
def smoothed (M R : ℕ) {n : ℕ} (h ψ : Fin n → RealTest) (u : Site → ℝ) (x : Site) : ℝ :=
  ∑ j, sample R (h j) x * average (M + 1) R (ψ j) u

/-- In thin slabs the potential is close to a finite combination of its spatial
averages with smooth deterministic coefficients. The constant does not depend on
the partition or on the thickness, and random weights with bounded moments are
allowed. -/
def FiniteRank : Prop :=
  ∀ L M : ℕ, ∀ B : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 →
    ∀ (n : ℕ) (h ψ : Fin n → RealTest), Partition κ M h ψ →
      ∀ᶠ R : ℕ in atTop, ∀ Q g, Source L R Q g → ∀ (a : Fin 3) (s : ℝ)
        (K : Site → SpinConfiguration N → ℝ), (∀ x, MemLp (K x) 4 ν.toMeasure ∧
          ∫ σ, K x σ ^ 4 ∂ν.toMeasure ≤ B) →
        (∑ x ∈ slab (M * R) a s (ε * R), ∫ σ, K x σ ^ 2 * (bulk β E R Q g x σ -
          smoothed M R h ψ (fun y => bulk β E R Q g y σ) x) ^ 2 ∂ν.toMeasure) / (R:ℝ) ^ 3 ≤
            C * ε * κ ^ ((1:ℝ)/32)

/-- In a spatial average the height may be replaced by its mean, in every moment. -/
def ErgodicReplacement : Prop :=
  ∀ (L M q : ℕ), 1 ≤ q → ∀ f : RealTest, Within M f → ∀ η : ℝ, 0 < η →
    ∀ᶠ R : ℕ in atTop, ∀ Q g, Source L R Q g →
      ∫ σ, |average M R f (fun x => lift β E x σ * bulk β E R Q g x σ) -
        ⟪E.p, magnetization ν⟫_ℝ * average M R f (fun x => bulk β E R Q g x σ)| ^ q
          ∂ν.toMeasure ≤ η

/-- The mean of the potential of a smooth source converges to its Newton
potential, continuity/stiffness.md (4). The mean height ⟪E.p, m⟫ is the
length of the projection of the magnetization divided by √2. -/
def MeanLimit (A : ℝ) : Prop :=
  ∀ (L M : ℕ) (f g : RealTest), Within L g → Within M f →
    Tendsto (fun R : ℕ => ∫ σ, average M R f
        (fun x => bulk β E R (box (L * R)) (sample R g) x σ) ∂ν.toMeasure) atTop
      (𝓝 (A / ⟪E.p, magnetization ν⟫_ℝ * newtonPair f g))

/-- The function on the space which is constant on the cells of side 1 / R. -/
def extend (R : ℕ) (u : Site → ℝ) (x : Fin 3 → ℝ) : ℝ := u fun i => ⌊R * x i⌋

/-- The laws of the cellwise constant extensions of the potentials are tight in
every finite Lebesgue space of a cube, uniformly over the sources. -/
def Tight : Prop :=
  ∀ (L M q : ℕ) [Fact ((1:ℝ≥0∞) ≤ q)] (η : ℝ), 0 < η →
    ∃ K : Set (Lp ℝ q (volume.restrict (Set.Icc (fun _ : Fin 3 => -(M:ℝ)) fun _ => M))),
      IsCompact K ∧ ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L R Q g →
        ν.toMeasure {σ | ¬ ∃ F ∈ K, F =ᵐ[volume.restrict (Set.Icc (fun _ : Fin 3 => -(M:ℝ))
          fun _ => M)] extend R fun x => bulk β E R Q g x σ} ≤ ENNReal.ofReal η

end Output

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
