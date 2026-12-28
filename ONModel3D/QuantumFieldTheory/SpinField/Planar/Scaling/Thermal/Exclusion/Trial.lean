module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Belt

/-! The two local four-cluster events from `flux/mass.md`, measured
under the two-wall weight of `pairball/wall.md` (2). The local tests
use the same sample. No independence is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open Filter MeasureTheory
open NonGaussian (betaChi)
open Thermal.Ring (inner)
open scoped Topology

/-- A trial at one lattice spacing and one choice of auxiliary parameters.
`false` and `true` select the inner and outer endpoints. The two indices of
`miss` specify the colour and sign missing from a crossing of the full band.
The functions and events are kept fixed as the law varies. -/
structure Trial (Ω : Type*) where
  wall : Bool → SpinConfiguration 2 → ℝ
  nonneg : ∀ e σ, 0 ≤ wall e σ
  endpoint : Bool → Set Ω
  miss : Bool × Bool → Set Ω

variable {Ω ι : Type*} [MeasurableSpace Ω] {B K : ℕ}

namespace Trial

variable (a : Trial Ω)

def good : Set Ω := a.endpoint false ∩ a.endpoint true

def success : Set Ω := a.good \ ⋃ k, a.miss k

/-- Unnormalized two-wall weight `FG dP`. -/
def tilt (spin : Ω → SpinConfiguration 2) (P : ProbabilityMeasure Ω) : Measure Ω :=
  P.toMeasure.withDensity fun ω =>
    ENNReal.ofReal (a.wall false (spin ω) * a.wall true (spin ω))

/-- Single-wall expectation in the specified graph. -/
def read (spin : Ω → SpinConfiguration 2) (P : ProbabilityMeasure Ω) (e : Bool) : ℝ :=
  ∫ ω, a.wall e (spin ω) ∂P.toMeasure

def critical (v : Belt Ω B K) (n : ℕ) : Measure Ω := a.tilt v.spin (v.law n betaChi)

/-- A joint event bound using only the two local losses. -/
theorem both {μ : Measure Ω} [IsFiniteMeasure μ] :
    μ.real Set.univ ≤ μ.real a.good +
      (μ.real (a.endpoint false)ᶜ + μ.real (a.endpoint true)ᶜ) := by
  have h : Set.univ ⊆ a.good ∪ ((a.endpoint false)ᶜ ∪ (a.endpoint true)ᶜ) := by
    unfold good
    tauto_set
  exact (measureReal_mono h).trans <| (measureReal_union_le _ _).trans <|
    add_le_add le_rfl (measureReal_union_le _ _)

end Trial

/-- Unnormalized critical mass predicted by the two-wall scaling law,
with radii `s = t / (4B)` and `T = 4B`. -/
def weight (B K : ℕ) (d : ℝ) : ℝ :=
  ((inner B K / (4 * B : ℝ)) / (4 * B : ℝ)) ^ d

theorem weight_pos {d : ℝ} (hB : 8 < B) (hK : 256 ≤ K) : 0 < weight B K d := by
  have ht := Ring.inner_pos hB hK
  unfold weight
  positivity

/-- Each local four-cluster test fails with limiting charged mass at most
one eighth. The two-wall normalization is imposed only at criticality. -/
structure Charged (l : Filter ι) (v : Belt Ω B K) (n : ι → ℕ) (d : ℝ)
    (a : ι → Trial Ω) : Prop where
  finite : ∀ᶠ i in l, IsFiniteMeasure ((a i).critical v (n i))
  total : Tendsto (fun i => ((a i).critical v (n i)).real Set.univ) l (𝓝 (weight B K d))
  loss : ∀ e, ∀ ε > (1 / 8 : ℝ), ∀ᶠ i in l,
    ((a i).critical v (n i)).real ((a i).endpoint e)ᶜ ≤ ε * weight B K d

/-- Reserve one quarter of the mass to absorb the errors of the three
limits. The remaining half works for both endpoints at once. -/
theorem Charged.eventually_good {l : Filter ι} {v : Belt Ω B K} {n : ι → ℕ}
    {d : ℝ} {a : ι → Trial Ω} (h : Charged l v n d a) :
    ∀ᶠ i in l, weight B K d / 2 ≤ ((a i).critical v (n i)).real (a i).good := by
  have hw : 0 < weight B K d := weight_pos v.collar v.size
  have h₁ : 7 / 8 * weight B K d < weight B K d :=
    mul_lt_of_lt_one_left hw (by norm_num)
  have h₂ : 1 / 8 < (3 / 16 : ℝ) := by norm_num
  filter_upwards [h.finite, h.total.eventually_const_lt h₁, h.loss false _ h₂,
    h.loss true _ h₂] with i hfin hm hi ho
  linarith only [hm, hi, ho, (a i).both (μ := (a i).critical v (n i))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
