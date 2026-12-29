module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Factor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform sibling bounds for the two normalization factors and the sample density -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config hit)
open NonGaussian (betaChi)
open Light.Plane

variable {ν : ProbabilityMeasure Config}

open Equator.Plane (place)
open Equator.Plane.Weight (Comparison)

variable {s u : Finset Bit} {i : Bit}

theorem trim_weight (hc : Comparison ν (place i.1) betaChi) (hs : s ⊆ u)
    (hi : i ∈ u) (q : Row u) :
    UniqueCFT.Entropy.weight (data ν) (Wave.restrictBits hs q) ≤
      cost i * UniqueCFT.Entropy.weight (data ν) (Wave.restrictBits hs (flip hi q)) := by
  by_cases hj : i ∈ s
  · rw [trim_flip hs hi q hj]
    exact weight_compare hc hj _
  rw [trim_fixed hs hi q hj]
  exact le_mul_of_one_le_left (weight_nonneg _ _) (cost_ge i)

theorem trim_inverse (hc : Comparison ν (place i.1) betaChi) (hs : s ⊆ u)
    (hi : i ∈ u) (q : Row u) :
    (Real.sqrt (UniqueCFT.Entropy.weight (data ν) (Wave.restrictBits hs q)))⁻¹ ≤
      cost i * (Real.sqrt (UniqueCFT.Entropy.weight (data ν) (Wave.restrictBits hs (flip hi q))))⁻¹ := by
  have h := trim_weight hc hs hi (flip hi q)
  rw [flip_flip] at h
  exact ratio_inv (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (cost_ge i)
    (ratio_root (weight_nonneg _ _) (cost_ge i) (trim_weight hc hs hi q))
    (ratio_root (weight_nonneg _ _) (cost_ge i) h)

theorem report_compare (hν : IsFreeBoundaryState betaChi ν) (p : Index)
    (hi : i ∈ Patch.total p) (q : Row (Patch.total p)) :
    report ν p q ≤ cost i ^ 3 * report ν p (flip hi q) := by
  have hc : Comparison (sample p.2.1) (place i.1) betaChi :=
    Equator.Plane.Weight.cube betaChi
      (Equator.Plane.Weight.member.mpr (Equator.Plane.mem_block.mp hi).1)
  have h₁ := trim_inverse (Equator.Plane.Weight.infinite hν _) (selected_subset ν p) hi q
  have h₂ := trim_inverse hc (selected_subset ν p) hi q
  have h₃ := ratio_root (weight_nonneg _ _) (cost_ge i) (weight_compare hc hi q)
  have h₀ := zero_le_one.trans (cost_ge i)
  simp only [report,norm_atom,norm_sampleAtom p (selected_subset ν p),trimRow]
  refine (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃
    (by positivity) (by positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
