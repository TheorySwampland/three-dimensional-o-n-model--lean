module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Activity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay for every possible letter, including those that become
active only after an insertion. The weight charges all sites
except the distinguished one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Finset
open Acceleration.Start (Operation Recipe)

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l k m n : ℕ} {D : Operation G}


open Real
open scoped Classical

variable {I A : Type} [Fintype A] {X : Finset I} {a C t : ℝ}
    {R : Recipe V G H} {P : (↥X → A) → Inputs V G} {cut : ℕ → Submodule ℝ G}

omit [NormedSpace ℝ H] in
theorem price (d : Activity A H X) (hx : X.Nonempty)
    (ht : 0 ≤ t) (ha : Fintype.card A * t * exp a ≤ 1)
    (hd : ∀ i, ‖d i‖ ≤ t^X.card*2) :
    Activity.size d * exp (a*(X.card-1:ℕ)) ≤ 2 * Fintype.card A * t := by
  have hh := sum_le_sum (s := univ) (fun i _ => hd i)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow] at hh
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  have hc := Nat.sub_add_cancel (card_pos.mpr hx)
  have h₀ : 0 ≤ (Fintype.card A:ℝ) * t * exp a := by positivity
  calc
    _ = 2 * ((Fintype.card A:ℝ) * t)^X.card * (exp a)^(X.card-1) := by
      rw [exp_mul_natCast,mul_pow]; ring
    _ = 2 * Fintype.card A * t * ((Fintype.card A:ℝ) * t * exp a)^(X.card-1) := by
      rw [mul_pow (↑(Fintype.card A) * t) (exp a),← hc,pow_succ]
      simp only [Nat.add_sub_cancel]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ h₀ ha)

def value (R : Recipe V G H) (P : Inputs V G) (z : ℝ × V) : H :=
  ∑' n, coeff R P z n

theorem weighted (hx : X.Nonempty) (hr : ∀ i, Registered R (P i) X.card cut)
    (hc : ∀ i, Cost R (P i) X.card C) (hC : 1 ≤ C) {z : ℝ × V}
    (hz : factor C*‖z‖ ≤ 1/2) (ha : Fintype.card A * (factor C*‖z‖) * exp a ≤ 1) :
    Activity.size (fun i => value R (P i) z) * exp (a*(X.card-1:ℕ)) ≤
      2 * Fintype.card A * (factor C*‖z‖) := by
  refine price _ hx (mul_nonneg (factor_nonneg hC) (norm_nonneg _)) ha fun i => ?_
  obtain ⟨hs,hb⟩ := absolute (hr i) (hc i) hz
  exact (norm_tsum_le_tsum_norm hs).trans hb

theorem sum_value [CompleteSpace H] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Recipe V E H} {L : E →L[ℝ] G}
    (he : Embeds S R L) (hp : Clears P R) (hr : ∀ i, Registered R (P i) X.card cut)
    (hc : ∀ i, Cost R (P i) X.card C) {z : ℝ × V} (hz : factor C*‖z‖ ≤ 1/2) :
    ∑ i, value R (P i) z = ∑' n, S.series n (fun _ => z) :=
  (unmarked_sum he hp z (x := fun i => value R (P i) z)
    (fun i => (absolute (hr i) (hc i) hz).1.of_norm.hasSum)).tsum_eq.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
