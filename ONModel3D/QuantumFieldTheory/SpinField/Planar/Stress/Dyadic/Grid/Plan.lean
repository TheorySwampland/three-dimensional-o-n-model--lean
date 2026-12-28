module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Project

/-! # The stationary root average in lattice units -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

/-- A Palm plan at a single pair of spacing and cutoff parameters. The
number of channels may grow, and only the public design is randomized here. -/
structure Plan where
  Ω : Type
  I : Type
  [meas : MeasurableSpace Ω]
  [finite : Fintype I]
  law : ProbabilityMeasure Ω
  data : Ω → Table I

attribute [instance] Plan.meas Plan.finite

/-- The random terms are defined on one common probability space at each
cutoff. The deterministic bound on signals need not be uniform in the cutoff. -/
structure Plan.Valid (P : Plan) (ν : Law) (M a B D : ℝ) (r : ℕ) : Prop where
  measurable : MeasurablePlan M P.data
  regular : ∀ ω, Regular ν r a B (P.data ω)
  bounded : ∃ L : ℝ, ∀ ω u σ, |(P.data ω).signal u σ| ≤ L
  channels : dimension P.I ≤ D * M ^ 3

def Plan.scalars (P : Plan) (ν : Law) (ℓ M K : ℝ) : Part → Observable :=
  raw ν ℓ M K P.law P.data

def Plan.value (P : Plan) (ν : Law) (ℓ M K : ℝ) : SpinConfiguration 2 → Tensor :=
  tensor (P.scalars ν ℓ M K)

def network (ν : Law) (K : ℝ) (P : ℝ → ℝ → Plan) : Network :=
  fun ℓ M => (P ℓ M).value ν ℓ M K

variable {ν : Law} {r : ℕ} {a B D K ℓ M : ℝ} {P : Plan}

theorem Plan.Valid.controlled (h : P.Valid ν M a B D r)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hK : 0 ≤ K) (hℓ : 0 < ℓ)
    (c : Part) : Controlled ν r
      (K * ℓ⁻¹ ^ 3 * (2 * cost a B M P.I (signalMoment a B))) (P.scalars ν ℓ M K c) := by
  obtain ⟨L, hL⟩ := h.bounded
  have hc (ω) := (h.regular ω).controlled_root ha hB hM (hL ω) c
  have hs := cost_nonneg ha hB hM P.I (signalMoment_pos ha hB).le
  have hb (ω σ) : |centered ν (root ν M c (P.data ω)) σ| ≤
      cost a B M P.I (L ^ 12) + cost a B M P.I (signalMoment a B) :=
    (abs_sub _ _).trans (add_le_add ((h.regular ω).root_le ha hB hM (hL ω) c σ)
      (hc ω).abs_mean)
  have he := Controlled.average P.law (by positivity : 0 ≤ 2 * cost a B M P.I (signalMoment a B))
    (fun ω => (hc ω).center) (h.measurable.centered ν c) hb
  exact he.mul_le (le_of_eq (abs_of_nonneg (by positivity : 0 ≤ K * ℓ⁻¹ ^ 3)))

theorem Plan.Valid.local_estimate (h : P.Valid ν M a B D r)
    (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hK : 0 ≤ K) (hℓ : 0 < ℓ) :
    Local ν (P.value ν ℓ M K) r
      (96 * (K * ℓ⁻¹ ^ 3 * (2 * cost a B M P.I (signalMoment a B)))) :=
  local_tensor hν (h.controlled ha hB hM hK hℓ)

/-- The scalar multiplier independent of the cutoff and the spacing. -/
def localPrice (a B D K : ℝ) : ℝ :=
  96 * (K * (2 * scorePrice a B * 5 ^ 3 * D ^ 7 * (1 + signalMoment a B + noiseMoment)))

theorem localPrice_pos (ha : 0 < a) (hB : 1 ≤ B) (hD : 0 < D) (hK : 0 < K) :
    0 < localPrice a B D K := by
  have hs := scorePrice_pos ha hB
  have ht := signalMoment_pos ha hB
  have hu := noiseMoment_nonneg
  unfold localPrice
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
