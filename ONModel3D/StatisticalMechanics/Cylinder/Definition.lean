module

public import ONModel3D.StatisticalMechanics.Cylinder.Definition.Transfer

/-!
# Spectrum at inverse width in the ordered phase

The width tends to infinity through the even integers at one fixed
temperature. Counts and traces are per internal copy. The same stiffness
and vacuum normalization enter every sector, momentum and energy window.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder

open Filter MeasureTheory Stiffness
open scoped InnerProductSpace Topology

/-- The bulk stiffness is measured in an actual ordered ergodic state
using a unit rotation from the magnetization axis into a transverse axis. -/
def IsBulkStiffness (N : ℕ+) (β ρ : ℝ) : Prop :=
  0 < ρ ∧ ∃ (ν : ProbabilityMeasure (SpinConfiguration N)) (e u : Spin N),
    IsErgodicGibbsState β ν ∧ magnetization ν = spontaneousMagnetization N β • e.val ∧
      ⟪e.val, u.val⟫_ℝ = 0 ∧
      HasResponse β ν (planeRotation e u) (planeRotation e u) ρ

/-- The collective rotation shift in the rescaled energy LE. -/
def shift (ρ c : ℝ) (L : ℕ+) : ℝ := c / (2 * ρ * L.val)

/-- A specified momentum selects matching Fourier labels. With no label
the multiplicity is summed over all transverse momenta. -/
def MatchesMomentum (p : Option Cylinder.Momentum) (a : Occupation) : Prop :=
  ∀ k, p = some k → totalMomentum a = k

variable {N d : ℕ+}

/-- At fixed positive integer aspect ratio r, the error in the heat
trace on a multiplicity space is less than ε. Both sums converge. -/
def TraceEstimate (β ρ lead c : ℝ) (L : ℕ+) (R : Action N d)
    (p : Option Cylinder.Momentum) (r : ℕ) (ε : ℝ) : Prop :=
  (∀ E : ℝ, Module.Finite ℂ (copies β lead L R p {E})) ∧
    ∃ t u : ℝ,
      HasSum (fun E : ℝ => (Module.finrank ℂ (copies β lead L R p {E}) : ℝ) *
        Real.exp (-(r : ℝ) * L.val * E)) t ∧
      HasSum (fun a : {a : Occupation // MatchesMomentum p a} =>
        (multiplicity R a.val : ℝ) * Real.exp (-(r : ℝ) * frequency a.val)) u ∧
      |t - Real.exp (-(r : ℝ) * shift ρ c L) * u| < ε

/-- Exact multiplicity on an open interval after subtracting the Casimir
shift. Only the oscillator frequencies in the interval contribute. -/
def WindowCount (β ρ lead c : ℝ) (L : ℕ+) (R : Action N d)
    (p : Option Cylinder.Momentum) (u v : ℝ) : Prop :=
  let I := {E : ℝ | L.val * E - shift ρ c L ∈ Set.Ioo u v}
  let B := copies β lead L R p I
  Module.Finite ℂ B ∧
    HasSum (fun a : {a : Occupation // MatchesMomentum p a ∧ frequency a ∈ Set.Ioo u v} =>
      multiplicity R a.val) (Module.finrank ℂ B)

/-- One width cutoff works for all internal types of degree at most
D√L and all momentum blocks, including their sum. -/
def Uniformly (N : ℕ+) (D : ℝ)
    (Q : ∀ (_L d : ℕ+), Action N d → ℝ → Option Cylinder.Momentum → Prop) : Prop :=
  ∀ᶠ L : ℕ+ in atTop, Even L.val →
    ∀ (d : ℕ+) (R : Action N d), IsType R → DegreeLE R (D * Real.sqrt L.val) →
      ∀ c : ℝ, HasCasimir R c → ∀ p, Admissible L p → Q L d R c p

/-- Every internal type contributing to a bounded LE window has degree
of order at most √L. Here all momenta are taken together. -/
def CoversLowEnergies (N : ℕ+) (β : ℝ) (lead : ℕ+ → ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ D : ℝ, 0 < D ∧ ∀ᶠ L : ℕ+ in atTop, Even L.val →
    ∀ (d : ℕ+) (R : Action N d), IsType R →
      copies β (lead L) L R none {E : ℝ | L.val * E ≤ B} ≠ ⊥ →
      DegreeLE R (D * Real.sqrt L.val)

/-- The first nonvacuum singlet cluster approaches 4π in units of LE.
There are ten states in that cluster and two at zero momentum.
The ten finite-width energies are allowed to split. -/
def FirstSingletCluster (N : ℕ+) (β : ℝ) (lead : ℕ+ → ℝ) : Prop :=
  ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ L : ℕ+ in atTop, Even L.val →
    let I := {E : ℝ | |L.val * E - 4 * Real.pi| < ε}
    let A := singlets β (lead L) N L none I
    let Z := singlets β (lead L) N L (some 0) I
    singlets β (lead L) N L none {E : ℝ | 0 < E ∧ L.val * E ≤ 4 * Real.pi - ε} = ⊥ ∧
    Module.Finite ℂ A ∧ Module.finrank ℂ A = 10 ∧
    Module.Finite ℂ Z ∧ Module.finrank ℂ Z = 2

/-- The full inverse-width law, equations (1) and (2) of the oscillator
draft. Endpoints in the counting law avoid the oscillator frequencies. -/
structure HasOscillatorSpectrum (N : ℕ+) (β ρ : ℝ) (lead : ℕ+ → ℝ) : Prop where
  vacuum : ∀ L : ℕ+, Even L.val → 4 ≤ L.val → IsVacuumValue N L β (lead L)
  casimir : ∀ (d : ℕ+) (R : Action N d), IsType R → ∃ c : ℝ, HasCasimir R c
  trace : ∀ D : ℝ, 0 < D → ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε →
    Uniformly N D (fun L _ R c p => TraceEstimate β ρ (lead L) c L R p r ε)
  count : ∀ D : ℝ, 0 < D → ∀ u v : ℝ, u < v →
    u ∉ Set.range frequency → v ∉ Set.range frequency →
    Uniformly N D (fun L _ R c p => WindowCount β ρ (lead L) c L R p u v)
  coverage : CoversLowEnergies N β lead
  singlet : FirstSingletCluster N β lead

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder
end
