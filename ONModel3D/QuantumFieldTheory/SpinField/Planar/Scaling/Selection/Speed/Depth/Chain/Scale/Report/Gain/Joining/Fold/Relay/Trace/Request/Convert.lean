module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Request.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Projection.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Time
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Replace the inverse cube of the terminal radius by the inverse cube of the physical separation, preserving the same prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Request

open Critical Filter Finset Real Reference WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Relay.Layout (Placed domain)
open Recovery.Letter (Sensor Word)
open TreeJet (Model)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open scoped Classical Topology

variable {m N j C k d L : ℕ} {ε σ H M G : ℝ}

variable {A : Type} [Fintype A] [MeasurableSpace A] {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {Q : Model (↥(domain m (C*j)) → A)}
    {P : Sensor A 0 L} {p : Site}

open MeasureTheory NonGaussian
open Recovery.Letter.Restart (Repeated)
open TreeJet (Measured)
open Stress.Fixed.Construction.Mesh.Root.Block (center)

variable [MeasurableSingletonClass A] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {Z : (↥(domain m (C*j)) → A) → Direction}

theorem convert_reading
    (hr : Repeated L P.read) (hm : Measured P ν Q)
    (hp : Restore.Passive hc P (C*j) (TreeJet.Transfer.ring hν).choose)
    (hf : (16:ℝ)^3 ≤ exp (ε/2*j))
    (ha : 8*(d:ℝ) ≤ ‖p‖) (hb : ‖p‖ ≤ 16*d)
    (h : Reading hc Q P N k d p (exp (H*j)) (exp (-M*j)) (exp (ε/2*j)) Z) :
    Lag.Endcap.Projection.Reading (C := C) (j := j) hν hc Q N k p ε H M Z := by
  obtain ⟨a,f,hf',hprice⟩ := h
  refine ⟨L,P,hr,hm,hp,d,ha,a,f,hf',hprice.trans ?_⟩
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (by have := a.room.minimum; omega)
  have ho : 0 < ‖p‖ := (mul_pos (by norm_num) hd).trans_le ha
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have he := pow_le_pow_left₀ (norm_nonneg _) hb 3
  rw [mul_pow] at he
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left hf (exp_pos _).le).trans_eq ?_
  rw [← exp_add,← add_mul,add_halves]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Request
end
