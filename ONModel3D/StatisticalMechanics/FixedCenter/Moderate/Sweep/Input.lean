module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Table
public import Mathlib.Order.Prod.Lex.Basic

/-! The interfaces between the parts of moderate.md, section 四: a scheme of steps which
reveal the coordinates in an order depending on the past, the fields which read only the
past, the square inequality, the solution operator, the visits of the pendants with their
estimator, and the pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory

section Scheme

/-- Finitely many steps in a linear order. The step `j` reads the coordinate `coord j` on
the event `act j`. -/
@[ext] structure Scheme (ι I C : Type) where
  coord : ι → I × C
  act : ι → Set (Table I C)

variable {ι I C : Type} [Fintype ι] [LinearOrder ι] [DecidableEq I] [DecidableEq C]

open Classical in
/-- The coordinates which have been read before the step `j`. -/
def Scheme.past (A : Scheme ι I C) (j : ι) (z : Table I C) : Finset (I × C) :=
  (Finset.univ.filter fun i => i < j ∧ z ∈ A.act i).image A.coord

/-- Every coordinate is read exactly once, and the past decides whether a step reads. -/
structure Scheme.Proper (A : Scheme ι I C) : Prop where
  measurable : ∀ j, MeasurableSet (A.act j)
  known : ∀ j z z', (∀ κ ∈ A.past j z, z κ = z' κ) → (z ∈ A.act j ↔ z' ∈ A.act j)
  fresh : ∀ j, ∀ z ∈ A.act j, A.coord j ∉ A.past j z
  full : ∀ z κ, ∃ j, z ∈ A.act j ∧ A.coord j = κ

/-- One function for every step, which reads the past and its own coordinate, is smooth in
its own coordinate and vanishes when the step does not read. -/
structure Admissible (A : Scheme ι I C) (w w' w'' : ι → Table I C → ℝ) : Prop where
  smooth : ∀ j, Smooth (A.coord j) (w j) (w' j)
  smooth' : ∀ j, Smooth (A.coord j) (w' j) (w'' j)
  vanish : ∀ j z, z ∉ A.act j → w j z = 0 ∧ w' j z = 0
  known : ∀ j z z', (∀ κ ∈ insert (A.coord j) (A.past j z), z κ = z' κ) →
    w j z = w j z' ∧ w' j z = w' j z'

variable [Fintype I] [Fintype C]

omit [LinearOrder ι] [DecidableEq I] [DecidableEq C] [Fintype C] in
/-- The sum of the readings of all steps. -/
def readings (D : Data I C) (A : Scheme ι I C) (w w' : ι → Table I C → ℝ) (z : Table I C) : ℝ :=
  ∑ j, D.flux (A.coord j) (w j) (w' j) z

omit [LinearOrder ι] [DecidableEq I] [DecidableEq C] [Fintype I] [Fintype C] in
/-- The part of the square which is kept. -/
def energy (D : Data I C) (A : Scheme ι I C) (w w' : ι → Table I C → ℝ) : ℝ :=
  ∑ j, ∫ z, D.cost (A.coord j) (w j) (w' j) z ∂D.law

/-- (A) The triangular square inequality along a scheme. -/
def SquareBound (D : Data I C) : Prop :=
  ∀ (ι : Type) [Fintype ι] [LinearOrder ι] (A : Scheme ι I C), A.Proper →
    ∀ w w' w'' : ι → Table I C → ℝ, Admissible A w w' w'' →
      energy D A w w' ≤ ∫ z, readings D A w w' z ^ 2 ∂D.law

/-- (B) Every centred tame function is approximated by readings. The fields of a step depend
only on the steps up to it. -/
def SolveBound (D : Data I C) : Prop :=
  ∀ (ι : Type) [Fintype ι] [LinearOrder ι] (F : Table I C → ℝ), Tame F → ∀ ε : ℝ, 0 < ε →
    ∃ w w' w'' : Scheme ι I C → ι → Table I C → ℝ,
      (∀ A, A.Proper → Admissible A (w A) (w' A) (w'' A) ∧
        ∫ z, (F z - ∫ y, F y ∂D.law - readings D A (w A) (w' A) z) ^ 2 ∂D.law ≤ ε) ∧
      ∀ A A' j, (∀ i ≤ j, A.coord i = A'.coord i ∧ A.act i = A'.act i) →
        w A j = w A' j ∧ w' A j = w' A' j

end Scheme

section Visit

/-- The visits of `n` sites in a fixed order. Before the visit `i` the rows in `read i ω z`
are known, `x` and `d` are the predictions of `X` and `X Y` at `site i`. The other sites
are listed by `rest`, and `axes` lists the outer coordinates, the first one is `Y`. -/
structure Visit (I C : Type) (n m : ℕ) where
  site : Fin n → I
  rest : Fin n → I
  axes : Fin (m + 1) → C
  read : Fin n → (Fin n → Bool) → Table I C → Finset I
  x : Fin n → (Fin n → Bool) → Table I C → ℝ
  d : Fin n → (Fin n → Bool) → Table I C → ℝ
  h : ℝ
  p : ℝ
  l : ℝ

/-- The value depends only on the rows in `R`. -/
def Knows {I C X : Type} (R : Table I C → Finset I) (f : Table I C → X) : Prop :=
  ∀ z z' : Table I C, (∀ v ∈ R z, ∀ k, z (v, k) = z' (v, k)) → f z = f z'

namespace Visit

variable {I C : Type} {n m : ℕ} (V : Visit I C n m)

/-- The site is read in the first round. -/
def pick (ω : Fin n → Bool) (i : Fin n) : Set (Table I C) :=
  {z | V.l ≤ V.x i ω z ∧ ω i = true}

/-- The coordinate `Y` of the visited site. -/
def height (i : Fin n) (z : Table I C) : ℝ := z (V.site i, V.axes 0)

/-- Two rounds through the visited sites, then the other sites. -/
abbrev Step (n m : ℕ) := Fin 3 ×ₗ Fin n ×ₗ Fin (m + 1)

def scheme (ω : Fin n → Bool) : Scheme (Step n m) I C where
  coord j := (if (ofLex j).1 = 2 then V.rest (ofLex (ofLex j).2).1
    else V.site (ofLex (ofLex j).2).1, V.axes (ofLex (ofLex j).2).2)
  act j := if (ofLex j).1 = 0 then V.pick ω (ofLex (ofLex j).2).1
    else if (ofLex j).1 = 1 then (V.pick ω (ofLex (ofLex j).2).1)ᶜ else Set.univ

/-- The weight of a family of coins. -/
def chance (ω : Fin n → Bool) : ℝ := ∏ i, if ω i then V.p else 1 - V.p

/-- The estimator of the square of `Y` at the visited site. -/
def guess (ω : Fin n → Bool) (i : Fin n) (z : Table I C) : ℝ :=
  if V.l ≤ V.x i ω z then
    2 * (V.d i ω z / V.x i ω z) * V.height i z + (if ω i then 1 / V.p else 0) *
      (V.height i z ^ 2 - 2 * (V.d i ω z / V.x i ω z) * V.height i z)
  else V.height i z ^ 2

variable [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

/-- The predictions of the visits for the law of `D`, and the one-site bound with the
constant `K`. -/
structure Valid (D : Data I C) (K : ℝ) : Prop where
  h_pos : 0 < V.h
  p_pos : 0 < V.p
  p_le : V.p ≤ 1
  l_pos : 0 < V.l
  site_injective : Function.Injective V.site
  rest_injective : Function.Injective V.rest
  site_ne_rest : ∀ i j, V.site i ≠ V.rest j
  site_or_rest : ∀ v, (∃ i, V.site i = v) ∨ ∃ i, V.rest i = v
  axes_bijective : Function.Bijective V.axes
  field_site : ∀ i, D.field (V.site i) = V.h
  read_zero : ∀ i ω z, i.val = 0 → V.read i ω z = ∅
  read_succ : ∀ (i j : Fin n) ω z, j.val = i.val + 1 → ∀ v, v ∈ V.read j ω z ↔
    v ∈ V.read i ω z ∨ (v = V.site i ∧ z ∈ V.pick ω i)
  known_x : ∀ i ω, Knows (V.read i ω) (V.x i ω)
  known_d : ∀ i ω, Knows (V.read i ω) (V.d i ω)
  causal : ∀ i ω ω', (∀ j < i, ω j = ω' j) →
    V.read i ω = V.read i ω' ∧ V.x i ω = V.x i ω' ∧ V.d i ω = V.d i ω'
  measurable_x : ∀ i ω, Measurable (V.x i ω)
  measurable_d : ∀ i ω, Measurable (V.d i ω)
  x_nonneg : ∀ i ω z, 0 ≤ V.x i ω z
  x_le_one : ∀ i ω z, V.x i ω z ≤ 1
  d_le_one : ∀ i ω z, |V.d i ω z| ≤ 1
  tower : ∀ i ω (G : Table I C → ℝ), Tame G → Knows (V.read i ω) G →
    ∫ z, G z * D.mag (V.site i) z ∂D.law = ∫ z, G z * V.x i ω z ∂D.law
  bound : ∀ i ω (A : Set (Table I C)) (w w' w'' : Table I C → ℝ), MeasurableSet A →
    Knows (V.read i ω) (fun z => z ∈ A) → (∀ z ∈ A, V.l ≤ V.x i ω z) →
    Smooth (V.site i, V.axes 0) w w' → Smooth (V.site i, V.axes 0) w' w'' →
    (∀ z ∈ A, ∀ z', (∀ v ∈ V.read i ω z, ∀ k, z (v, k) = z' (v, k)) →
      V.height i z = V.height i z' → w z = w z' ∧ w' z = w' z') →
    ∀ η : ℝ, 0 < η →
      |∫ z, A.indicator (fun z => D.mag (V.site i) z *
          (V.height i z - V.d i ω z / V.x i ω z) * w z) z ∂D.law| ≤
        ∫ z, A.indicator (fun z => K / (η * V.x i ω z ^ 2) +
          η * (D.two (V.site i) (V.site i) z * w' z ^ 2)) z ∂D.law

/-- The total cost of all visits. -/
def total (D : Data I C) : ℝ := ∑ i, ∑ ω, V.chance ω *
  ∫ z, Moderate.cost V.h V.p V.l (V.x i ω z) (V.d i ω z) ∂D.law

/-- (C) The pairing of the estimator with the readings along the schemes of the visits. -/
def PairBound (D : Data I C) (K : ℝ) : Prop :=
  ∀ w w' w'' : (Fin n → Bool) → Step n m → Table I C → ℝ,
    (∀ ω, Admissible (V.scheme ω) (w ω) (w' ω) (w'' ω)) →
    (∀ ω ω' j, (∀ i ≤ j, (V.scheme ω).act i = (V.scheme ω').act i) →
      w ω j = w ω' j ∧ w' ω j = w' ω' j) →
    ∑ ω, V.chance ω * ∫ z, (∑ i, V.guess ω i z) *
        readings D (V.scheme ω) (w ω) (w' ω) z ∂D.law ≤
      K * V.total D + 1 / 4 * ∑ ω, V.chance ω * energy D (V.scheme ω) (w ω) (w' ω)

/-- (D) The variance of the sum of squares of `Y` over the visited sites. -/
def VarianceBound (D : Data I C) (K : ℝ) : Prop :=
  ∫ z, (∑ i, V.height i z ^ 2 - ∫ y, ∑ i, V.height i y ^ 2 ∂D.law) ^ 2 ∂D.law ≤ K * V.total D

end Visit

end Visit

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
