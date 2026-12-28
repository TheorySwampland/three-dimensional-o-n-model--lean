module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Acceleration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Scale

/-! The acceleration score is a single Gaussian score minus a quadratic
velocity term. Its posterior moments use the same size of the report
as those of the first-order score. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Posterior

variable {I Ω : Type} [Fintype I] [TopologicalSpace Ω] [MeasurableSpace Ω]
    {x : I → Point 2} {S : I × Fin 2 → Ω → ℝ} {V : I → Label → Fin 2 → Ω → ℝ}
    {h : WindowData x S V} {ν : ProbabilityMeasure Ω} {c B : ℝ}

/-- Velocities for rigid motions in the reference frame. -/
def WindowData.driven (h : WindowData x S V) (i : I) (a : Label) (j : Fin 2) : Ω → ℝ :=
  h.drive i (probe a) j

omit [Fintype I] [MeasurableSpace Ω] in
theorem WindowData.local_driven (h : WindowData x S V) (y : I × Fin 2 → ℝ)
    (i : I) (a : Label) :
    ⇑(h.localScore y i (probe a)) = Posterior.score S h.driven y i a := by
  funext σ
  exact h.localScore_apply y i (probe a) σ

namespace Acceleration

variable (U : Acceleration h)

def second (b : Label) (i : I) (a : Label) (j : Fin 2) : Ω → ℝ :=
  U.change i a b j

omit [Fintype I] [MeasurableSpace Ω] in
theorem rate_eq (y : I × Fin 2 → ℝ) (i : I) (a b : Label) :
    ⇑(U.rate y i a b) = Posterior.score S (U.second b) y i a -
      (h.driven i a 0 * h.driven i b 0 + h.driven i a 1 * h.driven i b 1) := by
  funext σ
  simp only [rate, ContinuousMap.sub_apply,
    Fin.sum_univ_two, Posterior.score, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  rfl

def rateCost (c B : ℝ) (n : ℕ) :=
  let m := momentCost c B (2 * n)
  2 ^ n * (scoreCost c B n + 2 ^ n * ((m + m) + (m + m)))

theorem rateCost_pos (hc : 0 < c) (hB : 1 ≤ B) (n : ℕ) : 0 < rateCost c B n := by
  have := momentCost_pos hc hB (2 * n)
  have := scoreCost_pos hc hB n
  dsimp only [rateCost]
  positivity

theorem rate_bound (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (S u))
    (hd : ∀ i a j, Controlled ν c B (h.drive i (probe a) j))
    (hu : ∀ i a b j, Controlled ν c B (U.change i a b j))
    (y : I × Fin 2 → ℝ) (i : I) (a b : Label) (n : ℕ) :
    Bound ν S y (U.rate y i a b) n (rateCost c B n * size y ^ n) := by
  have hm (u) := (hS u).measurable
  have h₁ := score_bound (V := U.second b) hc hB hS (fun k a => hu k a b) y i a n
  let m := momentCost c B (2 * n)
  have h₂ (j : Fin 2) : Bound ν S y (h.driven i a j * h.driven i b j) n
      ((m + m) * size y ^ n) := by
    have hh := Bound.mul (d := n) ((hd i a j).bound hc hB hS y (2 * n))
      ((hd i b j).bound hc hB hS y (2 * n)) hm
    rw [pow_mul (Real.sqrt (size y)), Real.sq_sqrt (size_pos y).le] at hh
    rw [add_mul]
    exact hh
  rw [rate_eq]
  convert h₁.sub ((h₂ 0).add (h₂ 1) hm) hm using 1
  dsimp only [rateCost, m]
  ring

def rateCross (ν : ProbabilityMeasure Ω) (y : I × Fin 2 → ℝ) (i k : I) (a b d : Label) : ℝ :=
  let A : Ω → ℝ := U.rate y i a b
  let Y := score S h.driven y k d
  posterior ν S y (A * Y) - posterior ν S y A * posterior ν S y Y

variable [CompactSpace Ω] [OpensMeasurableSpace Ω]

theorem totalPair_eq (ν : ProbabilityMeasure Ω) (y : I × Fin 2 → ℝ)
    (j : I) (a b : Label) :
    (U.ordered ν y).totalPair j a b =
      (∑ i, mixed ν S h.driven y 2 ![i,j] ![a,b]) + posterior ν S y (U.rate y j a b) := by
  rw [U.totalPair, WindowData.totalScore, map_sum, LinearMap.sum_apply]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  let A := ⇑(h.localScore y i (probe a))
  let B := ⇑(h.localScore y j (probe b))
  change posterior ν S y (A * B) - posterior ν S y A * posterior ν S y B = _
  simp only [A, B, h.local_driven]
  rfl

theorem totalTriple_eq (ν : ProbabilityMeasure Ω) (y : I × Fin 2 → ℝ)
    (j k : I) (a b d : Label) :
    (U.ordered ν y).totalTriple j k a b d =
      (∑ i, mixed ν S h.driven y 3 ![i,j,k] ![a,b,d]) +
        U.rateCross ν y j k a b d + U.rateCross ν y k j a d b := by
  have he (j k : I) (a b d : Label) :
      covariance (mean ν h.signal y) (U.rate y j a b) (h.localScore y k (probe d)) =
        U.rateCross ν y j k a b d := by
    dsimp only [rateCross]
    rw [← h.local_driven]
    rfl
  rw [U.totalTriple, he, he, WindowData.totalScore, map_sum, LinearMap.sum_apply,
    LinearMap.sum_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl) rfl
  let A := ⇑(h.localScore y i (probe a))
  let B := ⇑(h.localScore y j (probe b))
  let C := ⇑(h.localScore y k (probe d))
  let P := posterior ν S y
  change P (A * B * C) - P (A * B) * P C - P (A * C) * P B - P (B * C) * P A +
    2 * P A * P B * P C = _
  simp only [A, B, C, h.local_driven]
  rfl

end Acceleration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation
end
