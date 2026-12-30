module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Hull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Stack.Grid
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The grid starts a positive distance from the lower rim. All earlier
angles have zero reading and can be placed at the first allowed angle.
This gives the exact exponent of the word bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Fan

open Real Set Stack
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {N : ℕ} {s l k : ℝ}

def angle (s : ℝ) (i : Fin N) : ℝ := max (s/4) (node N i)

def stations (N : ℕ) (s : ℝ) : List (ℝ × Fin N) := List.ofFn fun i => (angle s i,i)

theorem angle_zero (hs : 0 < s) (n : ℕ) : angle s (0 : Fin (n+1)) = s/4 := by
  rw [angle,Fin.val_zero,node_zero,max_eq_left (by positivity)]

theorem angle_mem (hs : 0 < s) (hs' : s ≤ 1) (i : Fin N) : angle s i ∈ Icc 0 π :=
  ⟨le_max_of_le_left (by positivity),max_le (by linarith only [hs',pi_gt_three]) (node_lt i.isLt).le⟩

theorem ordered (hs : 0 < s) (hs' : s ≤ 1) (N : ℕ) : Ordered (stations N s) := by
  refine ⟨List.forall_mem_ofFn_iff.mpr (fun i => angle_mem hs hs' i),List.pairwise_ofFn.mpr ?_⟩
  intro i j hij
  exact max_le_max le_rfl (node_mono N (Fin.le_iff_val_le_val.mp hij.le))

theorem price (hN : 0 < N) (s l : ℝ) :
    cost (fun _ => exp (π/N * l)) (stations N s) = exp (π*l) := by
  rw [cost,stations,List.map_ofFn,List.prod_ofFn]
  simp only [Function.comp_apply]
  rw [← exp_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {U : ℝ → H →ₗᵢ[ℂ] H}
    {W : List (ℝ × Fin N) → H}

theorem first_bound (hN : 0 < N) (hs : 0 < s) (hs' : s ≤ 1)
    (h : Words U M Ω (fun _ => exp (π/N * l)) W) (hΩ : ‖Ω‖ ≤ 1) (v : H) (hv : ‖v‖ ≤ 1) :
    ‖⟪v, W (stations N s)⟫_ℂ‖ ≤ exp (π*l) * sight M Ω v ^ (s/4/π) := by
  cases N with
  | zero => exact absurd hN (lt_irrefl _)
  | succ n =>
    have ho := ordered hs hs' (n+1)
    have hc := price hN s l
    rw [stations,List.ofFn_succ,angle_zero hs] at ho hc ⊢
    refine (h.inner_le hΩ _ _ _ _ rfl ho v).trans ?_
    rw [hc]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
      (rpow_nonneg (sight_nonneg _ _ _) _) ?_) (exp_pos _).le
    refine rpow_le_one (norm_nonneg v) hv (sub_nonneg.mpr ?_)
    exact (div_le_one pi_pos).mpr (by linarith only [hs',pi_gt_three])

/-- The norm budget at accuracy 1/k. -/
def budget (s l k : ℝ) : ℝ := exp (π*l) * (exp (π*l)/(1/k)) ^ (1/(s/4/π))

theorem near (hN : 0 < N) (hs : 0 < s) (hs' : s ≤ 1) (hk : 0 < k)
    (h : Words U M Ω (fun _ => exp (π/N * l)) W) (hΩ : ‖Ω‖ ≤ 1) (hc : Cyclic M.commutant Ω) :
    ∃ B ∈ M, ‖B‖ ≤ budget s l k ∧ ‖W (stations N s) - B Ω‖ ≤ 1/k :=
  exists_near_of_power hc hΩ (exp_pos (π*l)) (by positivity : 0 < s/4/π)
    (one_div_pos.mpr hk) (first_bound hN hs hs' h hΩ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Fan
end
