module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The time window and squared tail in disorder/slice.md (6) and
disorder/gap.md (7), (10). The time window allows a fixed enlargement
for the displacements of the marked sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Scale

open PhaseDiagram.Decay (axis)
open PhaseDiagram.Decay.Radial (rad)

/-- The time cutoff and the quadratic gain on short displacements. -/
def weight (n : ℕ) (x : Site) : ℝ :=
  if (x 2).natAbs ≤ 16 * n then (min 1 ((1 + (rad x : ℝ)) / n)) ^ 2 else 0

def J (n : ℕ) (G : Site → ℝ) : ℝ := ∑' x, weight n x * G x

def tailSq (n : ℕ) (G : Site → ℝ) : ℝ := ∑' x, if n < rad x then G x ^ 2 else 0

/-- A summable kernel of mass s with an axial majorant of comparable
weighted mass. -/
structure Input (G : Site → ℝ) (C s : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ G x
  summable : Summable G
  mass : ∑' x, G x = s
  antitone : Antitone fun r => G (axis r)
  le_axis : ∀ x, G x ≤ G (axis (rad x))
  axis_sum : ∀ R : ℕ, ∑ i ∈ Finset.range (R + 1), (1 + (i : ℝ)) ^ 2 * G (axis i) ≤ C * s

variable {G : Site → ℝ} {C s : ℝ}

theorem weight_nonneg (n : ℕ) (x : Site) : 0 ≤ weight n x := by
  unfold weight
  split
  · exact sq_nonneg _
  exact le_rfl

theorem weight_le_one (n : ℕ) (x : Site) : weight n x ≤ 1 := by
  unfold weight
  split
  · exact pow_le_one₀ (by positivity) (min_le_left _ _)
  exact zero_le_one

theorem summable_weight (hg : ∀ x, 0 ≤ G x) (hs : Summable G) (n : ℕ) :
    Summable fun x => weight n x * G x :=
  Summable.of_nonneg_of_le (fun x => mul_nonneg (weight_nonneg n x) (hg x))
    (fun x => mul_le_of_le_one_left (hg x) (weight_le_one n x)) hs

theorem Input.mass_nonneg (h : Input G C s) : 0 ≤ s :=
  h.mass ▸ tsum_nonneg h.nonneg

theorem Input.J_nonneg (h : Input G C s) (n : ℕ) : 0 ≤ J n G :=
  tsum_nonneg fun x => mul_nonneg (weight_nonneg n x) (h.nonneg x)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Scale
end
