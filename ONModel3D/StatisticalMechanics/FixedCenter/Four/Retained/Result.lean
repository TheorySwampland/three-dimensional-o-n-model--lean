module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained.Split
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Result

/-! The four angular tests control the retained part of the transport derivative. Only the exact exceptional cost remains to be estimated by the small-radius and high-current bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained

open Finset MeasureTheory Real
open Four.Stream (Graph Base Snapshot Profile Table)
open Rotation (rate U W)
open Velocity (radius)
open Word (floorSize)
open PhaseDiagram
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

variable (u : E → ℝ) {t b s K D C : ℝ}
  {ν : Measure (Snapshot N V E)} [IsProbabilityMeasure ν]

theorem estimate (P : Word.Ready G t C) (hD : Shift.Entropy ν (G.snap s)
    (D * t ^ 2 * Fintype.card V)) (hd : Fill.Degree G)
    (ht : Word.Small t) (hb : 0 < b) (hs : 0 < s) (hs' : s ≤ 1)
    (hK : 1 ≤ K) (hK' : K ≤ t ^ (-0.00005 : ℝ)) (hsk : s*K ≤ 1)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) :
    |∫ x, ∑ i, rate G u s x i ∂ν| ≤
      64 * K ^ 2 * t ^ (0.00015:ℝ) * (∫ x, ∑ i, Difference.cost G u b s x i ∂ν) +
      4 * (2 * D + C) * t ^ (0.5005:ℝ) * Fintype.card V +
      8 * (∫ x, ∑ i, remainder G u t b s x i ∂ν) := by
  have hT' := hT.mono fun _ hx i => (hx i).2
  have h := bound G u ht hb hs hK hsk hq hT
    (Real.rpow_pos_of_pos ht.pos (0.00015:ℝ)).le
    (B := (2*D + C) * t ^ (0.5005:ℝ) * Fintype.card V)
    (fun p k => Word.estimate P hD hd ht hs hs' hK hK' hq hT' p k
      (measurable_cutoff G u t b hs p k)
      (integrable_square G u ht hb hs hK hsk hq hT p k))
  simpa only [mul_assoc] using h

theorem estimate_small (P : Word.Ready G t C) (hD : Shift.Entropy ν (G.snap s)
    (D * t ^ 2 * Fintype.card V)) (hd : Fill.Degree G)
    (ht : Word.Small t) (hb : 0 < b) (hs : 0 < s) (hs' : s ≤ 1)
    (hK : 1 ≤ K) (hK' : K ≤ t ^ (-0.00001 : ℝ)) (hsk : s*K ≤ 1)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) :
    |∫ x, ∑ i, rate G u s x i ∂ν| ≤
      4608 * t ^ (0.00015:ℝ) * (∫ x, ∑ i, Difference.cost G u b s x i ∂ν) +
      4 * (2 * D + C) * t ^ (0.5005:ℝ) * Fintype.card V +
      8 * (∫ x, ∑ i, remainder G u t b s x i ∂ν) := by
  have hT' := hT.mono fun _ hx i => (hx i).2
  have hk : K ≤ t ^ (-0.00005:ℝ) := hK'.trans
    (Real.rpow_le_rpow_of_exponent_ge ht.pos ht.unit (by norm_num))
  have h := bound_small G u ht hb hs hK hsk hq hT hK'
    (B := (2*D + C) * t ^ (0.5005:ℝ) * Fintype.card V)
    (fun p k => Word.estimate_base P hD hd ht hs hs' hK hk hq hT' p k
      (measurable_cutoff G u t b hs p k)
      (integrable_square G u ht hb hs hK hsk hq hT p k))
  simpa only [mul_assoc] using h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained
end
