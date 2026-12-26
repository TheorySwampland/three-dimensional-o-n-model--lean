module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Frequency

/-! Bound the cost of a single visit by the same power in every branch.
The late cross term uses the tower identity at the preceding decision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round

open Moderate Scan Precise Stage

variable {N : ℕ+} {T : Type} [Fintype T] [DecidableEq T]

namespace Input

variable [Nonempty T] (B : Input N T)

theorem denominator (j : Index) :
    B.M * (B.h / B.P.p j) * avg B.H B.P (penalty B.hab B.H B.P j) ≤
      140 * amount B.u := by
  have hm : 0 ≤ B.M * (B.h / B.P.p j) :=
    mul_nonneg B.band.mpos.le (div_nonneg B.band.field.le (B.valid.1 j).le)
  have hc : 0 ≤ 1 / B.P.lower j ^ 2 := by positivity
  have hp : Mass B.α (B.row j) := B.form.mass j
  cases hp with
  | regular test price =>
    have h₁ := (B.visit j).regular test (B.band.toTiny.cut_le (B.form.basic j))
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (B.frequency j) (by positivity))
    exact (mul_le_mul_of_nonneg_left h₂ hm).trans (B.band.regular price)
  | split test high low =>
    have h₁ := (B.visit j).split test B.cutoff
      (div_pos (Real.rpow_pos_of_pos B.pos _) (by norm_num))
    have h₂ := h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (B.low_tail j (B.moments_at j)) hc))
    exact (mul_le_mul_of_nonneg_left h₂ hm).trans (B.band.split high low)
  | harmonic test price mean dev =>
    exact (mul_le_mul_of_nonneg_left ((B.moments_at j).harmonic test) hm).trans
      (B.band.harmonic price mean dev)

theorem pending_bound {i : Index} (test : B.P.byTwo i = false) :
    avg B.H B.P (Stage.pending B.hab B.H B.P i) ≤ (B.row i).cut B.u * (B.row i).freq B.u :=
  (pending_le B.hab B.cont B.valid test).trans
    (mul_le_mul_of_nonneg_left (B.frequency i) (B.valid.2.2 i).le)

theorem mixed_bound (j : Index) :
    B.M * avg B.H B.P (cross B.hab B.H B.P j B.c) ≤ 5 * amount B.u := by
  have hp : Mixed B.α j.val (B.row j) := B.form.mixed j
  cases hp with
  | normal first second =>
    have hh := (B.moments_at j).normal B.band.mpos.le
      (Real.rpow_pos_of_pos B.pos ((B.row j).e/6))
    exact (mul_le_mul_of_nonneg_left hh B.band.mpos.le).trans (B.band.normal first second)
  | tower i z succ test le mean dev =>
    let l : Index := ⟨i, by omega⟩
    have hz := Real.rpow_pos_of_pos B.pos z
    have hh := (B.moments_at j).tower (B.band.high.trans (B.band.toTiny.exp le)) hz
    rw [entry_eq B.hab B.H B.P B.cont l j succ] at hh
    have hk := hh.trans (add_le_add
      (mul_le_mul_of_nonneg_left (B.pending_bound (i := l) test) hz.le) le_rfl)
    exact (mul_le_mul_of_nonneg_left hk B.band.mpos.le).trans
      (B.band.tower (s := B.row l) mean dev)

theorem cost_le (j : Index) :
    B.M * Stage.cost B.hab B.H B.P j B.c B.h ≤ 145 * amount B.u := by
  rw [Stage.cost, mul_add, ← mul_assoc]
  linarith only [B.denominator j, B.mixed_bound j]

end Input

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round
end
