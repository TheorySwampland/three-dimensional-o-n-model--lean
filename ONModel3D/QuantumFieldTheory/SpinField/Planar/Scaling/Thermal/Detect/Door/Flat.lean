module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Product
import Mathlib.Tactic.Linarith

/-! The cost of a fixed number of separated planar deletion groups is
exponential in their area, with one constant for all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem factors_flat (ht : Current.BoundedTwist)
    (K : Type) [Fintype K] (L J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ m r : ℕ, 64 ≤ m → m ≤ r →
      ∀ (D : K → Finset LatticeBond) (A : K → Finset Site),
        (∀ k, ∀ e ∈ D k, e.1 ∈ A k ∧ target e ∈ A k) →
        (∀ k, A k ⊆ box (L * r)) → (∀ k, Flat J (A k)) →
        (Pairwise fun i j => ∀ u ∈ A i, ∀ v ∈ A j, (m : ℝ) ≤ ‖u - v‖) →
        (∫ σ, ∏ k, factor β ν (D k) σ ∂ν.toMeasure) ≤ Real.exp (C * ((r : ℝ) / m) ^ 2) := by
  obtain ⟨M,hM,h⟩ := uniform_flat ht L J
  refine ⟨((Fintype.card K : ℝ) + 1) * (2 * M), by positivity, ?_⟩
  intro β ν hν m r hm hr D A hd ha hf hs
  have hdis : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun u hu hv => ?_
    have hn := hs hij u hu u hv
    rw [sub_self, norm_zero] at hn
    exact (not_le.mpr (by positivity : (0 : ℝ) < m)) hn
  have hc (i : K) (s : Finset K) (hi : i ∉ s) :
      ∀ Ω, Angle.UniformCross Ω (A i) (s.biUnion A) (M * ((r : ℝ) / m) ^ 2) := by
    refine h m r (by omega) hr _ _ (ha _) (hf _) ?_
    intro u hu v hv
    obtain ⟨j,hj,hv⟩ := Finset.mem_biUnion.mp hv
    exact hs (fun he : i = j => hi (he.symm ▸ hj)) u hu v hv
  refine (integral_prod_factor_le hν hd hdis hc Finset.univ).trans ?_
  rw [Finset.card_univ, ← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg hM.le (sq_nonneg ((r : ℝ) / m))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door
end
