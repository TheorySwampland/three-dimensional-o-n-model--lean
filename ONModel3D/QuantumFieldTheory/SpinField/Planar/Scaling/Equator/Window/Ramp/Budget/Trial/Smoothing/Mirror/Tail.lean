module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail.Geometry
import Mathlib.Tactic.Linarith

/-! # Uniform exponential moments of the two-color active-cluster count -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open XY.Current (internalBonds)
open Classical

variable {A U B Λ : Finset Site} {ω : BondState A} {i : Fin 2} {x y : Site}

open Stress.Fixed.Gap.Arm.Tail (Stage)
open WallGate

variable {M : ℝ}

/-- All positive integer radii, all center sites and all finite free extensions.
The observed bonds end at the outer cube wall, so two components
that coalesce only in the exterior are counted separately. -/
theorem large (ht : Current.BoundedTwist) (hM : 1 ≤ M) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ (r L : ℕ) (x : Site) (Λ : Finset Site),
      1 ≤ r → k*r ≤ L → move x (box L) ⊆ Λ →
      (∑ ω : BondState (move x (box L)),
        M ^ count (move x (box r)) (move x (cubeWall L)) ω *
          ∫ σ, kernel ω σ ∂(XY.freeLaw betaChi Λ).toMeasure) ≤ 2 := by
  obtain ⟨σ,C,K,hσ,hC,_,hp,_⟩ := Thin.power ht
  have hs : 0 < σ := by linarith
  obtain ⟨d,hd,hk,hp'⟩ := Stage.choose_divisor hs C K
    (sq_pos_of_pos (zero_lt_one.trans_le hM))
  refine ⟨d+1,by omega,fun r L x Λ hr hL ha => ?_⟩
  rw [Nat.succ_mul] at hL
  have hl : r < L := by have := Nat.mul_pos hd hr; omega
  exact two_color ha (inside hl.le) (fun _ hy hz _ _ h => stay (hr.trans hl.le) hy hz h)
    (separate hl) hM (fun V _ => small hs hC.le hp hd hk hp' hr (by omega) V Λ)

theorem bound (ht : Current.BoundedTwist) (hM : 1 ≤ M) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ (r : ℕ) (x : Site) (Λ : Finset Site),
      1 ≤ r → move x (box (k*r)) ⊆ Λ →
      (∑ ω : BondState (move x (box (k*r))),
        M ^ count (move x (box r)) (move x (cubeWall (k*r))) ω *
          ∫ σ, kernel ω σ ∂(XY.freeLaw betaChi Λ).toMeasure) ≤ 2 := by
  obtain ⟨k,hk,h⟩ := large ht hM
  exact ⟨k,hk,fun r x Λ hr => h r _ x Λ hr le_rfl⟩

theorem moment (ht : Current.BoundedTwist) (hM : 1 ≤ M) :
    ∃ k : ℕ, ∃ C : ℝ, 2 ≤ k ∧ 0 < C ∧ ∀ (r : ℕ) (x : Site) (Λ : Finset Site),
      1 ≤ r → move x (box (k*r)) ⊆ Λ →
      (∑ ω : BondState (move x (box (k*r))),
        M ^ count (move x (box r)) (move x (cubeWall (k*r))) ω *
          ∫ σ, kernel ω σ ∂(XY.freeLaw betaChi Λ).toMeasure) ≤ C := by
  obtain ⟨k,hk,h⟩ := bound ht hM
  exact ⟨k,2,hk,by norm_num,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail
end
