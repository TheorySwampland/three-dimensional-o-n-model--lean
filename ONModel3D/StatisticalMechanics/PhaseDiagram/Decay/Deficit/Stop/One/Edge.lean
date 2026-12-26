module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Finite

/-! The exceptional steps of a segment decomposition. Only the rising part pays the number
of steps. The other term pays at most its full square function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Ladder Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open scoped Classical

variable {Ω V ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {J K m : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V] [Fintype ι]
  {Λ : Scale V} {τ : ℝ}

namespace Column

variable (B : Column S V) (P : Panel B.site m J Λ ι) (I : Option (Set V))

local notation "c" => weight B.site m J Λ I

variable {C : ℝ}

/-- Cost per exceptional step of the derivative in the column equation. -/
def edgePrice (J : ℕ) (Λ : Scale V) (m : ℕ) (C : ℝ) :=
  totalSquare J Λ.A Λ.L Λ.T Λ.height Λ.v * (18 * (1 / (m:ℝ)) * C ^ 2)

omit [DecidableEq V] in
theorem edgePrice_nonneg : 0 ≤ edgePrice J Λ m C :=
  mul_nonneg (totalSquare_nonneg Λ.v_pos) (by positivity)

theorem shock_sq {g u x y : ℝ} (hg : g ^ 2 ≤ (4*1:ℝ)/m) (hu : u ^ 2 ≤ 9/4)
    (hx : |x| ≤ C) :
    (u * (g*x + y)) ^ 2 ≤ 18 * (1 / (m:ℝ)) * C ^ 2 + 9/2 * y^2 := by
  have h₁ : (g*x+y)^2 ≤ 2*(g^2*x^2) + 2*y^2 := by nlinarith [sq_nonneg (g*x-y)]
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at h₂
  have h₃ := mul_le_mul hg h₂ (sq_nonneg _) (by positivity)
  rw [mul_pow]
  exact (mul_le_mul hu h₁ (sq_nonneg _) (by norm_num)).trans (by rw [mul_div_assoc] at h₃; linarith)

variable (hg : ∀ k ξ, B.γ k ξ ^ 2 ≤ 1/m)
  (hb : ∀ k ξ, ∀ a : Walk.Entry V, a.1 ≤ J+1 → |B.read k ξ a| ≤ C)
include hg hb

theorem step_le (k : Fin K) (ξ : Record K) :
    ‖B.noise c k ξ‖ ^ 2 ≤ edgePrice J Λ m C +
      9/2 * ‖Report.shift Report.final c Report.table B.residual k ξ‖ ^ 2 := by
  rw [noise,Report.norm_shift,Report.norm_shift,edgePrice]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right
    (labelWeight_sq_le (J := J) (A := Λ.A) (L := Λ.L) (T := Λ.T) (H := Λ.height)
      B.site m Λ.v_pos I) (by positivity)) le_rfl)
  rw [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  split_ifs with h
  · have h₁ := shock_sq (B.gainAt_le zero_le_one k ξ (hg k ξ)).2
      (S.chance.is_noise.upper _ k.isLt ξ) (y := B.residual k ξ (Report.table a))
      (hb k.val ξ (Walk.prepend (B.site k) (Report.table a))
        (Nat.succ_le_succ (Nat.le_of_lt_succ a.1.isLt)))
    rw [shock,B.glow_eq,mul_pow,mul_pow (c a)]
    exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans_eq (by unfold weight; ring)
  · positivity

theorem edge_le (E : Finset (Fin K)) (ξ : Record K) :
    (∑ k ∈ E, ‖B.noise c k ξ‖ ^ 2) ≤ E.card * edgePrice J Λ m C + 9/2 * B.lowPart c ξ := by
  refine (sum_le_sum fun k _ => B.step_le I hg hb k ξ).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun _ _ _ => sq_nonneg _)) (by norm_num))

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
