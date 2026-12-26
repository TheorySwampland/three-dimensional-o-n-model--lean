module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Plan
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Mass
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Mixed
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage.Cross
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage.Penalty
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage.Retention
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage.Rare

/-! Input to the finite scan estimate. Each information bound needs
the actual cumulative intensity only up to the current stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round

open Moderate Scan Precise Stage

variable {N : ℕ+} {T : Type} [Fintype T] [DecidableEq T]

structure Input (N : ℕ+) (T : Type) [Fintype T] [DecidableEq T] where
  a : Fin N
  b : Fin N
  c : Fin N
  hab : a ≠ b
  H : (Vertex T → Spin N) → ℝ
  u : ℝ
  α : ℝ
  M : ℝ
  h : ℝ
  band : Band u α M h
  visit : ∀ j, Observation hab H (plan T u α) j c
  info : ∀ j v, u ^ 10 ≤ v → v ≤ 1 → intensity hab H (plan T u α) j ≤ v →
    Sweep.Bounds hab H (plan T u α) j c M u v
  detail : 1.72 ≤ α → Rare hab H (u^(8.8 + 2*α)) (u^(4.01:ℝ)) (u^(2*α-3.36))

namespace Input

variable (B : Input N T)

abbrev P := plan T B.u B.α
abbrev row (i : Index) := program B.α i.val
abbrev value (i : Index) := avg B.H B.P (entrance B.hab B.H B.P i)

theorem form : Shape B.α := shape B.band.range

theorem valid : B.P.Valid := B.band.valid T

theorem cont : Continuous B.H := (B.visit 0).cont

theorem pos : 0 < B.u := B.band.pos

theorem cutoff : 2 * (B.u^B.α/8) ≤ B.M := by linarith only [B.band.low]

theorem moment (j : Index) (hd : ∀ i ≤ j, B.value i ≤ (B.row i).freq B.u) :
    Moments B.hab B.H B.P j B.c B.M ((B.row j).error B.u) := by
  have hb := B.form.basic j
  have hi := B.info j ((B.row j).info B.u) (B.band.toTiny.info_ge hb)
    (B.band.toTiny.info_le hb) (B.band.intensity B.value j hd)
  rw [← B.band.toTiny.rate]
  exact moments B.band.pos (B.visit j) hi

theorem low_tail (i : Index) (m : Moments B.hab B.H B.P i B.c B.M ((B.row i).error B.u)) :
    avg B.H B.P (tail B.hab B.H B.P i (dev B.hab B.H B.P i B.M) (B.u^B.α/8)) ≤
      (B.row i).tail B.u B.α :=
  (m.tail_avg (signal_dev B.hab B.cont B.P i B.M) m.first
    (div_pos (Real.rpow_pos_of_pos B.band.pos _) (by norm_num))).trans (B.band.toTiny.deviation _ _)

end Input

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round
end
