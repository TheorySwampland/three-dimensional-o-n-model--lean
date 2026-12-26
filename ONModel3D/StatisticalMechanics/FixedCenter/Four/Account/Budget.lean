module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Account.Terminal
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Account.Center

/-! For a fixed coin tape the accepted costs are covered by the
denominator and cross terms. The remaining sites pay the terminal term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account

open MeasureTheory LeeYang PhaseDiagram Moderate Moderate.Sweep Scan Trial
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped Classical

variable {N : ℕ+} {k R m : ℕ}
local notation "T" => DyadicTorus k

namespace Setup
variable (B : Setup N k R m)

abbrev factorCost := 16 * Site.constant / B.h

theorem constant_ge : 1 ≤ Site.constant :=
  Real.one_le_exp_iff.mpr (by norm_num)

theorem factor_nonneg : 0 ≤ B.factorCost :=
  div_nonneg (mul_nonneg (by norm_num) Site.constant_pos.le) B.window.hpos.le

theorem single {p r b F G : ℝ} (hp : 0 < p) (hg : 0 ≤ G)
    (hr : r ≤ 2*G) (hb : b ≤ F) :
    8 / B.h * r + 16 * Site.constant / p * b ≤ B.factorCost * (B.h / p * F + G) := by
  have hh := B.window.hpos
  have hk := Site.constant_pos
  rw [mul_add, add_comm (B.factorCost * _)]
  apply add_le_add
  · calc
      _ ≤ 8 / B.h * (2*G) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = 16 / B.h * G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by norm_num) constant_ge) hh.le) hg
  · refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 16 * Site.constant / p)).trans_eq ?_
    unfold factorCost
    field_simp

variable (ω : Tape (DyadicTorus k) (R+1))

def pendingSum := ∑ x : T,
  mean B.H (Stage.pending B.hab B.H B.P (Fin.last R) x ω)

def charge (i : Slot T (R+1)) :=
  B.h / B.P.p (stage i) * mean B.H (Stage.penalty B.hab B.H B.P (stage i) (B.P.site i) ω) +
    mean B.H (Stage.cross B.hab B.H B.P (stage i) B.c (B.P.site i) ω)

theorem pending_nonneg : 0 ≤ B.pendingSum ω := by
  apply Finset.sum_nonneg
  intro x _
  apply Record.mean_nonneg
  intro σ
  rw [Stage.pending]
  split
  · exact ((B.observation _).point x ω σ).1
  · exact le_rfl

theorem cross_nonneg (i : Slot T (R+1)) :
    0 ≤ mean B.H (Stage.cross B.hab B.H B.P (stage i) B.c (B.P.site i) ω) := by
  apply Record.mean_nonneg
  intro σ
  obtain ⟨hx, _, _, hz⟩ := (B.observation (stage i)).point (B.P.site i) ω σ
  exact mul_nonneg ((Stage.entry_weight B.hab B.cont B.P _).nonneg _ _ _) (mul_nonneg hx hz)

theorem budget_le :
    B.test.budget ω B.D B.h Site.constant ≤ B.factorCost * ((∑ i, B.charge ω i) + B.pendingSum ω) := by
  rw [Test.budget, mul_add, add_comm (B.factorCost * _)]
  apply add_le_add
  · simp_rw [B.terminal]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by linarith only [constant_ge] : 4 ≤ 16 * Site.constant) B.window.hpos.le)
        (B.pending_nonneg ω)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => B.single (B.valid.1 (stage i))
      (B.cross_nonneg ω i) (B.center_le ω i) (B.jump_le ω i)

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account
end
