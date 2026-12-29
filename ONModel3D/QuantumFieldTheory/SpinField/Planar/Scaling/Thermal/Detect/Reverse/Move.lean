module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Move.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move.Detour

/-! Transporting a flat family around a stationary family, with constants
common to all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Move

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Stress.Fixed.Construction.Reverse.Move
open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState shift translate)
open scoped Topology

variable {β : ℝ}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open WallGate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem four_bound (ht : Current.BoundedTwist)
    (K T : Type) [Fintype K] [Fintype T] (L J : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ n m p : ℕ, 64 ≤ m → m ≤ p → p ≤ n →
      ∀ (i : Fin 3) (b : ℤ), |b| ≤ ((L*n:ℕ):ℤ) →
      ∀ (D : K → Finset LatticeBond) (A : K → Finset Site), Pack L J n m D A →
        (∀ k, ∀ x ∈ A k, b + 4*p ≤ x i) →
      ∀ (E : T → Finset LatticeBond) (B : T → Finset Site), Pack L J n m E B →
        (∀ k, ∀ x ∈ B k, x i ≤ b) →
      ∀ f, Test n f → (∀ x ∈ box n, x i ≤ b) →
      ∀ M H : ℝ, Real.exp (C*((n:ℝ)/m)^2) ≤ M → 0 ≤ H → H ≤ n →
        (∀ v ∈ box (travel L*n), v i ≤ -(((2*L+8)*n:ℕ):ℤ) →
          |moment ν (word β ν D) (f * word β ν E) v| ≤ M * Real.exp (-H)) →
        |moment ν (word β ν D) (f * word β ν E) 0| ≤
          C*M * Real.exp (-(c * ((p:ℝ)/n) * H)) := by
  obtain ⟨d,hD,hr⟩ := ready ht K T L J
  obtain ⟨c,C,hc,hc',hC,hs⟩ := returns (8*stride L) (by have := stride_ge L; omega)
  refine ⟨c^4,max d (C^4),by positivity,hD.trans_le (le_max_left _ _),?_⟩
  intro β ν hν n m p hm hmp hpn i b hb D A hA ha E B hB hy f hf hx M H hM hH hHn hend
  have hM' : 0 < M := (Real.exp_pos _).trans_le hM
  have hcost : Real.exp (d*((n:ℝ)/m)^2) ≤ M :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))).trans hM
  have hs' := hr β ν hν n m hm (hmp.trans hpn) D A hA E B hB f hf M hcost
  obtain ⟨j,hij⟩ : ∃ j : Fin 3, i ≠ j := (show ∀ i : Fin 3, ∃ j : Fin 3, i ≠ j by decide) i
  have hu : support A ⊆ box ((L+1)*n) := by
    intro x hx'
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx'
    exact raise_box (hA.inside k hk) (Nat.le_succ L)
  have hv : (box n : Set Site) ∪ support B ⊆ box ((L+1)*n) := by
    rintro x (hx'|hx')
    · exact mem_box_norm.mpr ((mem_box_norm.mp hx').trans (Nat.cast_le.mpr (by
        rw [add_mul,one_mul]
        omega)))
    · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx'
      exact raise_box (hB.inside k hk) (Nat.le_succ L)
  have hh : ∀ x ∈ support A, b + 4*p ≤ x i := by
    intro x hx'
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx'
    exact ha k x hk
  have hl : ∀ y ∈ (box n : Set Site) ∪ support B, y i ≤ b := by
    rintro y (hy'|hy')
    · exact hx y hy'
    · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hy'
      exact hy k y hk
  refine (detour hs' hs hc hc' hC (by omega) hmp hpn hu hv hij hb hh hl
    hM' hH hHn hend).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hM'.le) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Move
end
