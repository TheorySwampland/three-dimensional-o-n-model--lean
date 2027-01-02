module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Prepare.Both
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Tangent.Agree
import Mathlib.Tactic.Linarith

/-! Preparations in the two physical collars lie in the common tangent domain of every pair of intermediate disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central


open Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω z : H} {A : ℝ}

open Thermal.Dose.Transport.Physical (disc)
open Boost.Collar (gap)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)

variable {B D : VonNeumannAlgebra H} {N : Set ℂ → VonNeumannAlgebra H} {L : ℝ}

theorem restrict (h : Prepared M Ω z A) (hi : M ≤ B) : Prepared B Ω z A := by
  intro s hs
  obtain ⟨X,hX,hn,he⟩ := h s hs
  exact ⟨X,hi hX,hn,he⟩

theorem prepared (ht : Both N Ω z L A)
    (hi : N (disc (1-Boost.Collar.gap L)) ≤ B) (ho : D ≤ N (disc (1+Boost.Collar.gap L))) :
    Prepared B.commutant.commutant Ω z A ∧ Prepared D.commutant Ω z A := by
  rw [VonNeumannAlgebra.commutant_commutant]
  exact ⟨restrict ht.inner hi,restrict ht.outer (anti ho)⟩

theorem rate (hA : 1 ≤ A) (ht : Prepared M.commutant Ω z A) : Corner.Approx.Rate M z Ω := by
  refine ⟨A,zero_lt_one.trans_le hA,fun n hn => ?_⟩
  have hh : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨Y,hy,h₁,h₂⟩ := ht _ hh
  refine ⟨Y,hy,h₁,h₂.trans ?_⟩
  have hb : 1 ≤ A * (1 + log n) :=
    one_le_mul_of_one_le_of_one_le hA (le_add_of_nonneg_right (log_nonneg hh))
  rw [exp_neg,← one_div]
  exact div_le_div₀ (zero_le_one.trans hb) hb (zero_lt_one.trans_le hh)
    (by linarith only [add_one_le_exp (n:ℝ)])

theorem tangent (hA : 1 ≤ A) (ht : Both N Ω z L A)
    (hi : N (disc (1-Boost.Collar.gap L)) ≤ B) (ho : D ≤ N (disc (1+Boost.Collar.gap L))) :
    Tangent.Both B D z Ω :=
  ⟨rate hA (prepared ht hi ho).2,rate hA (prepared ht hi ho).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
