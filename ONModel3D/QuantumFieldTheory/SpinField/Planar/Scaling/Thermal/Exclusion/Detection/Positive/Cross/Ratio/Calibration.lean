module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Probe

/-! Two observation planes suffice for each charge. At one lattice
unit of time only the inverted leg is measured. At two units both
legs are measured. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio

open Filter
open Selection.Threshold (Fiber)
open Mixing (RegularHeat)
open Delete.Exterior (Motion System PointField)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {N : ι → ℕ} {P : Fiber}
  [CompleteSpace P.E] {A : Frame P l} {G : Motion P} {χ ψ : P.Charge}
  {d b : ℝ} {J : ℕ} {x : P.E} {R : Requirement P l N}

structure Calibration (A : Frame P l) (G : Motion P) (N : ι → ℕ) (χ : P.Charge) : Prop where
  start : Probe A G N 1 (P.bottom χ) (G.J (P.ground χ))
  direct : Probe A G N 2 (P.bottom χ) (P.ground χ)
  reverse : Probe A G N 2 (P.bottom χ) (G.J (P.ground χ))

variable (h : System A G N J b) (hn : Tendsto N l atTop) (hh : RegularHeat P)
include h hn hh

theorem Probe.triple (hp : Probe A G N 2 d x) (hx : ‖x‖ = 1) :
    G.H (G.H x) = (3:ℝ)^(-d) • G.L 3 x := by
  have he := hp.step_eq hx h hn hh (by decide)
  rw [Nat.cast_ofNat,show (2:ℝ)+1 = 3 by norm_num,← one_add_one_eq_two,
    add h hn hh one_pos one_pos,one,one] at he
  exact he

theorem Calibration.unit (q : Calibration A G N χ) :
    terminal χ (G.terminal 1) = P.ground χ := by
  have hw : ‖G.J (P.ground χ)‖ = 1 := (G.mirror_norm _).trans (P.unit _)
  have he := q.start.step_eq hw h hn hh (by decide)
  rw [Nat.cast_one,one,one_add_one_eq_two] at he
  simp only [terminal,Motion.terminal,ContinuousLinearMap.comp_apply,mul_one,he,map_smul,
    G.reflect _ (by norm_num : (0:ℝ)<2),G.twice]
  rw [G.product _ (by norm_num) _ (by norm_num),mul_inv_cancel₀ (by norm_num),G.identity,
    smul_smul,← Real.rpow_add (by norm_num : (0:ℝ)<2),add_neg_cancel,Real.rpow_zero,one_smul]

theorem Calibration.forward (q : Calibration A G N χ) :
    G.Forward (P.bottom χ) (P.ground χ) :=
  Ratio.forward h hn hh (q.unit h hn hh)
    (q.reverse.triple h hn hh ((G.mirror_norm _).trans (P.unit _)))

theorem Calibration.field (q : Calibration A G N χ)
    (Y : Signed.Realization (frame A G) χ ψ R) :
    PointField A (G.orbit (P.bottom χ) (P.ground χ)) (P.bottom χ) Y.K :=
  Ratio.field h hn hh (q.unit h hn hh) (q.direct.triple h hn hh (P.unit _)) Y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio
end
