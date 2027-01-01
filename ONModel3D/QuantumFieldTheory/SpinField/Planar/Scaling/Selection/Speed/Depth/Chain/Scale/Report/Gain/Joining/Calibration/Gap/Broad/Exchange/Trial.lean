module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange.Pinned

/-! Space and spin motion of the mixed exterior, padding and source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange

open Network Network.Flow
open Recovery.Letter.Restart.Symmetry (Group3)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Invariant)
open Mark.Orbit (polarity abs_polarity)
open Symmetry.Cube (probe family action Preserves probe_push family_cancel push_mul push_one)
open Symmetry (move rotate_based)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u γ : ℝ} {η : Wide} {m : ℕ}
    (β : Group3 →* Equiv.Perm A) (g : Group3)
    (h : Room F u η γ) (o : F.Tables)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hp : Preserves F (Flow.value F.cost F.period_pos o η.width))
    (T : Trial F u A m)

def trial : Trial F u A m where
  pad := (β g).symm T.pad
  outside := family g⁻¹ T.outside
  cover := T.cover.turn _
  probability := Symmetry.rotate β g T.probability
  children := Symmetry.move β action g T.children

theorem trial_source : (trial β g T).source = Symmetry.move β action g T.source :=
  (rotate_based β action T.children T.probability g).symm

def factor := polarity g.2 (family g⁻¹ T.outside)

theorem factor_ne : factor g T ≠ 0 :=
  abs_pos.mp (by rw [factor,abs_polarity]; exact one_pos)

include hp

theorem turn_test (x : Mass F u) :
    probe h o (family g⁻¹ T.outside) x =
      factor g T * probe h o T.outside (action g⁻¹ x) := by
  have he := probe_push h o hp g
    (T.cover.turn g⁻¹) x
  rw [family_cancel] at he
  rw [action,inv_inv]
  exact he

theorem turn_input (x : Mass F u) :
    probe h o (family g⁻¹ T.outside) (action g x) = factor g T * probe h o T.outside x := by
  rw [turn_test g h o hp T,action,inv_inv,action,push_mul,mul_inv_cancel,push_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange
end
