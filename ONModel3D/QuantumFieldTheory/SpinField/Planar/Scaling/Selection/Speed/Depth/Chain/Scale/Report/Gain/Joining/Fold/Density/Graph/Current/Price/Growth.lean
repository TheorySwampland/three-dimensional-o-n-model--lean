module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Price.Expense
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform exponential envelope for a single color before the equilibrium projection. Its rate is independent of the old diagram, the incident period and the direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price

open Finset Filter Network WordJet
open Network.Flow (Frame Wide Tuning Hulled Sphere)
open Meet.Graph (Entries)
open Exterior.Measured
open Real (exp log)
open scoped Classical Matrix Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {k : ℕ} {A B H Z : ℝ}

variable {κ : Type} [Fintype κ] {F : Frame κ} {C W : ℝ} {m : ℕ}

def factor (F : Frame κ) := 24 * (Fintype.card κ:ℝ) * Cost.weight F

theorem factor_nonneg (F : Frame κ) : 0 ≤ factor F :=
  mul_nonneg (by positivity) (zero_le_one.trans (Cost.one F))

theorem multiplier (F : Frame κ) (hH : 1 ≤ H) (m : ℕ) :
    2 * (F.ratio.val^(3*(m+1)) *
      (Fintype.card κ * (3*(Cost.weight F * (H + 3*H*H))*H))) ≤
        factor F * F.ratio.val^(3*(m+1)) * H^3 := by
  have h₀ := F.ratio.property
  have hp := zero_le_one.trans hH
  have hF := zero_le_one.trans (Cost.one F)
  have h₁ : H + 3*H*H ≤ 4*H^2 := by linarith only [le_mul_of_one_le_right hp hH]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₁ hF) (by norm_num : (0:ℝ) ≤ 3)) hp)
        (Nat.cast_nonneg (Fintype.card κ))) (pow_pos h₀ _).le) two_pos.le).trans_eq ?_
  rw [factor]
  ring

theorem growth (F : Frame κ) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ D ≥ (1:ℝ), ∀ {W H Z : ℝ} {k m : ℕ} {p : Hulled} {u f : Flow.Family → Direction}
      {G : Sphere → Matrix κ κ Direction} {M : Matrix κ κ Direction},
      1 ≤ W → (m:ℝ) ≤ B*W → 1 ≤ H → H ≤ exp (C*W) → Z ∈ Set.Icc (0:ℝ) 1 →
      Readings F k Z H p m u f →
      (∀ a c, Comparison k Z H (G (F.sink (m+1) p.2) a c) (M a c)) →
      ∀ c, testNorm k 1 (Limb.grow F u G p.1 p.2 m c) ≤ exp (D*W) := by
  have hF := factor_nonneg F
  have hL := Real.log_nonneg F.ratio_ge
  have hR := F.ratio.property
  refine ⟨1 + factor F + 3*(B+1)*log F.ratio.val + 3*C,?_,?_⟩
  · exact ((le_add_of_nonneg_right hF).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  intro W H Z k m p u f G M hw hm hH hh hz h he c
  have hf : factor F ≤ exp ((1+factor F)*W) :=
    (le_trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) hw)) (le_add_of_nonneg_right zero_le_one)).trans
        (Real.add_one_le_exp _)
  have h₁ := ((limb h hz he c).actual hz.2).trans (multiplier F hH m)
  refine h₁.trans ((mul_le_mul (mul_le_mul hf (ratio F hw hm) (pow_pos hR _).le (Real.exp_pos _).le)
    (pow_le_pow_left₀ (zero_le_one.trans hH) hh 3) (by positivity) (by positivity)).trans_eq ?_)
  rw [← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_add]
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price
end
