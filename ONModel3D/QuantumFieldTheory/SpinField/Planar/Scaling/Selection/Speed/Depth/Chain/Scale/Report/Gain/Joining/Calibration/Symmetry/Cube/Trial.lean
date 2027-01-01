module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Plan

/-! Turn the whole trial including the inactive padding. Absorb
the delay into the outer word before turning it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow
open Recovery.Letter.Restart.Symmetry (Group3)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Invariant)
open Mark.Orbit (polarity abs_polarity)
open Gap.Ready (Trial)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u γ : ℝ} {η : Wide} {m : ℕ}
    (β : Group3 →* Equiv.Perm A) (g : Group3)
    (h : Room F u η γ) (o : F.Tables)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hp : Preserves F (Flow.value F.cost F.period_pos o η.width))
    (T : Trial F u A m)

def exterior (T : Trial F u A m) := delayed F T.delay T.outside

def trial : Trial F u A m where
  pad := (β g).symm T.pad
  outside := family g⁻¹ (exterior T)
  far := remote _ (far _ T.far)
  delay := 0
  probability := Symmetry.rotate β g T.probability
  children := move β action g T.children

theorem trial_source : (trial β g T).source = move β action g T.source :=
  (rotate_based β action T.children T.probability g).symm

def factor := polarity g.2 (family g⁻¹ (exterior T))

theorem factor_ne : factor g T ≠ 0 :=
  abs_pos.mp (by rw [factor,abs_polarity]; exact one_pos)

theorem push_one (x : Mass F u) : push 1 x = x := by
  apply N.ext
  intro t
  rw [eval_push]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  rw [pull_at,turn_one]
  have he : polarity (1 : Group3).2 w.val = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    split <;> rfl
  rw [he,one_mul]

include hi in
theorem read_old : Trial.screen.probe h o T = probe h o (exterior T) :=
  delay h o T.delay T.far hi

theorem read_new :
    Trial.screen.probe h o (trial β g T) = probe h o (family g⁻¹ (exterior T)) :=
  at_zero h o _

include hp

theorem turn_test (x : Mass F u) :
    probe h o (family g⁻¹ (exterior T)) x =
      factor g T * probe h o (exterior T) (action g⁻¹ x) := by
  have he := probe_push h o hp g
    ((Cover.of_remote (far T.delay T.far) h.upper).turn g⁻¹) x
  rw [family_cancel] at he
  rw [action,inv_inv]
  exact he

theorem turn_input (x : Mass F u) :
    probe h o (family g⁻¹ (exterior T)) (action g x) = factor g T * probe h o (exterior T) x := by
  rw [turn_test g h o hp T,action,inv_inv,action,push_mul,mul_inv_cancel,push_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
