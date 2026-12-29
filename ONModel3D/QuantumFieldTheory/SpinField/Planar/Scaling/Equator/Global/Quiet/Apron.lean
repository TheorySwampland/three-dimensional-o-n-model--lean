module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Apron.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Board
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! The discarded tail of the quadratic addition has vanishing area
at fixed lattice spacing. Thus any positive power for a single jump
suffices, with no lattice cutoff in the final estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot (charge)
open Arm.Slot.Step.Apron

variable {S : Finset Sweep.Site → ℝ} {m : Shoulder.Form} {M p : ℝ}

theorem apron (hs : Submodular S) (he : ExteriorMonotone S) (hm : SiteBound S M)
    (hp : 0 < p) (h : Shoulder.Estimate S m p) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧ ∀ {N a r₁ r₂ : ℝ}, 0 < N → 0 < a →
      a/N ≤ 1/1024 → 128*(a/N) ≤ η → N ≤ r₁ → N ≤ r₂ →
      charge S (W N a) (tube' r₁ a) (tube' r₂ a \ tube' r₁ a) ≤ K * (128*(a/N))^p := by
  obtain ⟨η,C,hη,hC,hb⟩ := boards h
  let K := C / (1 - (1/2:ℝ)^p)
  have hd : 0 < 1 - (1/2:ℝ)^p :=
    sub_pos.mpr (rpow_lt_one (by norm_num) (by norm_num) hp)
  have hK : 0 ≤ K := div_nonneg hC hd.le
  have hK' : K * (1 - (1/2:ℝ)^p) = C := div_mul_cancel₀ _ hd.ne'
  refine ⟨η,K,hη,hK,?_⟩
  intro N a r₁ r₂ hN ha hl hu h₁ h₂
  let Y := tube' r₂ a \ tube' r₁ a
  have iterate (n : ℕ) {x u : ℝ} {B : Set ℂ} (hx : 0 < x) (hx' : x ≤ a)
      (hf : Fit N x u B Y) :
      charge S (W N x) B Y - K * (128*(x/N))^p ≤
        1440*M*a^2*(x/N)*(1/2:ℝ)^n := by
    induction n generalizing x u B with
    | zero =>
      rw [pow_zero,mul_one]
      exact (sub_le_self _ (by positivity)).trans
        (terminal hf hm hN hx (by linarith only [hx,hx'] : x ≤ 3*a))
    | succ n ih =>
      have hl' := div_le_div_of_nonneg_right hx' hN.le
      have hxN := hl'.trans hl
      have hcost := hb _ _ _ hN hx hxN
        ((mul_le_mul_of_nonneg_left hl' (by norm_num : (0:ℝ) ≤ 128)).trans hu) hf.height
      have hnext := ih (half_pos hx) ((half_le_self hx.le).trans hx') (hf.next hN hx)
      rw [show 128*(x/2/N) = (128*(x/N))*(1/2) by ring, mul_rpow (by positivity)
        (by norm_num : (0:ℝ) ≤ 1/2)] at hnext
      rw [pow_succ (1/2:ℝ) n]
      rw [div_right_comm x 2 N] at hnext
      rw [← hK'] at hcost
      linarith only [hf.step hs he hN hx hxN,hcost,hnext]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (1440*M*a^2*(a/N))
  rw [mul_zero] at ht
  exact sub_nonpos.mp (ge_of_tendsto ht (.of_forall fun n =>
    iterate n ha le_rfl (initial hN ha hl h₁ h₂)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
