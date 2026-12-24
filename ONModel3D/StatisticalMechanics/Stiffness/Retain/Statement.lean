module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Block
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Boxes

/-! The retained set of an ordered phase at zero field and its representatives,
continuity/road.md sections 2 and 3, for any number of components.

For a common environment η the retained set is `kept β E t η`, where both
heights are at least t. For two environments, the last one read by the first
colour and the first one read by the second colour, the obstacle contains the
low sites of every environment between them. The gradient of a function moved
to its representatives is paid by the energy of the function, with a weight
which depends only on the obstacle and has all moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open MeasureTheory
open Color
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open Mark (Axes)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical ENNReal

variable {N : ℕ+}

section Obstacle

/-- The sites where the first colour is low in the environment `last` or the
second colour is low in the environment `past`. Along a path which only
increases the angles these are all sites which are low at some time. -/
def low (β : ℝ) (E : Axes N) (t : ℝ) (past last : SpinConfiguration N) : Set Site :=
  {x | height β 0 (amplitude E.p last) x < t} ∪ {x | height β 0 (amplitude E.q past) x < t}

/-- The obstacle set of two environments: the low sites and all sites within
distance two of them. -/
def obstacle (β : ℝ) (E : Axes N) (t : ℝ) (past last : SpinConfiguration N) : Set Site :=
  near (low β E t past last) 2

/-- The retained set of one environment. -/
def kept (β : ℝ) (E : Axes N) (t : ℝ) (η : SpinConfiguration N) : Set Site :=
  retained (obstacle β E t η η)

/-- The union of the filled components which contain x. It is the maximal
filled block around x, and it is empty at a retained site. -/
def block (D : Set Site) (x : Site) : Set Site := {y | ∃ a ∈ D, x ∈ hull D a ∧ y ∈ hull D a}

/-- The first site of a set in the lexicographic order, and x if there is none. -/
def first (x : Site) (B : Set Site) : Site :=
  if h : ∃ y ∈ B, ∀ z ∈ B, toLex y ≤ toLex z then h.choose else x

/-- The representative of a site: the first outer neighbour of its block, and the
site itself if it is retained. -/
def agent (D : Set Site) (x : Site) : Site := first x (outer (block D x))

/-- The least radius around x of a box which contains every filled component
within distance two of x. -/
def radius (D : Set Site) (x : Site) : ℕ :=
  sInf {l | ∀ a ∈ D, (∃ y ∈ hull D a, dist x y ≤ 2) → ∀ y ∈ hull D a, dist x y ≤ l}

/-- The least l such that every site within distance l + 2 has radius at most l. -/
def reach (D : Set Site) (x : Site) : ℕ := sInf {l | ∀ z, dist x z ≤ (l + 2 : ℕ) → radius D z ≤ l}

/-- The price of the detour around the blocks at a bond. -/
def weight (D : Set Site) (e : LatticeBond) : ℝ := 3 * (2 * (reach D e.1 : ℝ) + 5) ^ 6

/-- The sum of the two jump rates across a bond. -/
def conductance (β : ℝ) (E : Axes N) (η : SpinConfiguration N) (e : LatticeBond) : ℝ :=
  β * (height β 0 (amplitude E.q η) e.1 * height β 0 (amplitude E.p η) (target e) +
    height β 0 (amplitude E.q η) (target e) * height β 0 (amplitude E.p η) e.1)

/-- The energy of a function on the lattice, each bond counted once. -/
def energy (β : ℝ) (E : Axes N) (η : SpinConfiguration N) (u : Site → ℝ) : ℝ≥0∞ :=
  ∑' e : LatticeBond, ENNReal.ofReal (conductance β E η e * (u (target e) - u e.1) ^ 2)

end Obstacle

section Claim

variable (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))

/-- road.md (6): separated boxes with a bounded inverse-distance energy rarely
all contain a low site. The rate grows with the radius. -/
def IsRare (v : SpinSpace N) : Prop :=
  ∀ K : ℝ, ∃ (r₀ : ℕ) (M C c : ℝ), 0 < c ∧ ∀ r ≥ r₀, ∀ S : Finset Site, Scalar.Separated r S →
    (∀ x ∈ Scalar.cells r S, ∑ y ∈ Scalar.cells r S, (1 + dist x y)⁻¹ ≤ K * (r:ℝ) ^ 2) →
      (shade E ν).toMeasure.real {η | ∀ z ∈ S, ∃ x ∈ move z (box r),
        height β 0 (amplitude v η) x < Real.exp (-(M * r))} ≤ C * Real.exp (-(c * S.card * r))

/-- road.md section 2: the height has a power tail at zero. -/
def HasPowerTail (v : SpinSpace N) : Prop :=
  ∃ C c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x t, 0 < t →
    (shade E ν).toMeasure.real {η | height β 0 (amplitude v η) x < t} ≤ C * t ^ c

/-- road.md (8), (9): for two environments with an arbitrary joint law, whose
marginals are at most K times the law of the environment, all blocks are finite,
and a block of diameter at least l around a site is rare. -/
def HasSmallBlocks (t : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∀ (Q : Measure (SpinConfiguration N × SpinConfiguration N)) (K : ℝ≥0∞),
    1 ≤ K → K ≠ ∞ → Q.map Prod.fst ≤ K • (shade E ν).toMeasure →
      Q.map Prod.snd ≤ K • (shade E ν).toMeasure →
        (∀ᵐ w ∂Q, Tame (obstacle β E t w.1 w.2)) ∧
        ∀ (x : Site) (l : ℕ), Q {w | ∃ y ∈ block (obstacle β E t w.1 w.2) x,
            ∃ z ∈ block (obstacle β E t w.1 w.2) x, (l:ℝ) ≤ dist y z} ≤
          K * ENNReal.ofReal (C * Real.exp (-(c * (l:ℝ) ^ (1/4 : ℝ))))

/-- The obstacle, the representatives and the weights are random variables and
move with the environment. -/
structure IsStationary (t : ℝ) : Prop where
  measurable_kept : ∀ x, MeasurableSet {η : SpinConfiguration N | x ∈ kept β E t η}
  measurable_agent : ∀ x, Measurable fun η : SpinConfiguration N => agent (obstacle β E t η η) x
  measurable_weight : ∀ e, Measurable fun η : SpinConfiguration N =>
    weight (obstacle β E t η η) e
  kept_shift : ∀ c η x, x ∈ kept β E t (shift c η) ↔ c + x ∈ kept β E t η
  agent_shift : ∀ c (η : SpinConfiguration N) x,
    c + agent (obstacle β E t (shift c η) (shift c η)) x = agent (obstacle β E t η η) (c + x)
  weight_shift : ∀ c (η : SpinConfiguration N) (e : LatticeBond),
    weight (obstacle β E t (shift c η) (shift c η)) e = weight (obstacle β E t η η) (c + e.1, e.2)

/-- On the retained set and within distance two of it both heights are at least t. -/
def IsHigh (t : ℝ) : Prop :=
  ∀ (η : SpinConfiguration N), ∀ x ∈ kept β E t η, ∀ y, dist x y ≤ 2 →
    t ≤ height β 0 (amplitude E.p η) y ∧ t ≤ height β 0 (amplitude E.q η) y

/-- road.md section 3: representatives are near, also when read backwards. -/
def HasNearAgents (t : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∀ (x : Site) (l : ℕ), (shade E ν).toMeasure.real
    {η | ∃ y, (y = x ∨ agent (obstacle β E t η η) y = x) ∧
      (l:ℝ) ≤ dist y (agent (obstacle β E t η η) y)} ≤ C * Real.exp (-(c * (l:ℝ) ^ (1/4 : ℝ)))

/-- All moments of the weights are bounded. -/
def HasWeightMoments (t : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ e, ∫⁻ η, ENNReal.ofReal (weight (obstacle β E t η η) e ^ k)
    ∂(shade E ν).toMeasure ≤ ENNReal.ofReal C

/-- road.md (11): the weighted gradient of the function read at the
representatives is at most a constant times the energy. -/
def HasDetours (t : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᵐ η ∂(shade E ν).toMeasure, ∀ u : Site → ℝ,
    ∑' e : LatticeBond, ENNReal.ofReal ((u (agent (obstacle β E t η η) (target e)) -
        u (agent (obstacle β E t η η) e.1)) ^ 2 / weight (obstacle β E t η η) e) ≤
      ENNReal.ofReal C * energy β E η u

/-- potential.md section 3: a function which is square summable on the retained
set has a small mean square at its representatives in every box. The factor Z
depends only on the obstacle and has all moments, uniformly in the box. -/
def HasSobolev (t : ℝ) : Prop :=
  ∃ Z : Site → ℕ → SpinConfiguration N → ℝ≥0∞, (∀ z R, Measurable (Z z R)) ∧
    (∀ k : ℕ, ∃ C : ℝ, ∀ z, ∀ R ≥ 1,
      ∫⁻ η, Z z R η ^ k ∂(shade E ν).toMeasure ≤ ENNReal.ofReal C) ∧
    ∀ᵐ η ∂(shade E ν).toMeasure, ∀ u : Site → ℝ,
      (Summable fun x => if x ∈ kept β E t η then u x ^ 2 else 0) → ∀ z, ∀ R ≥ 1,
        ENNReal.ofReal (∑ x ∈ move z (box R), u (agent (obstacle β E t η η) x) ^ 2) ≤
          ENNReal.ofReal ((R:ℝ) ^ 2) * energy β E η u * Z z R η

/-- The results of continuity/road.md sections 2 and 3 which later pages use,
at one threshold for both colours. -/
structure HasRetainedSet (t : ℝ) : Prop where
  positive : 0 < t
  stationary : IsStationary β E t
  high : IsHigh β E t
  small : HasSmallBlocks β E ν t
  near : HasNearAgents β E ν t
  moment : HasWeightMoments β E ν t
  detour : HasDetours β E ν t
  sobolev : HasSobolev β E ν t

end Claim

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
