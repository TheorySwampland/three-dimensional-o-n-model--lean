module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Entrance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Range.Scope
import Mathlib.Tactic.Linarith

/-! Locate the actual insertion in the enlarged physical box even for positive offsets. The enlarged level also pays for the position of the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Critical Filter Network
open Lag.Axis (scale)
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp log)
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {J C j d N B m k i n : ℕ} {v : ℤ}


variable (u : Segment F d j J k v)
namespace Segment


variable {A : Type} [Fintype A] {K : Reference.Channel (width m) A}
    {R ρ : Spacing} {b : Book κ} {ε : ℝ} {p : Site}

theorem context (hF : F.period = (width m:ℝ))
    (hj : 7 ≤ J) (hd : 4*N+8 ≤ d) (hp : ‖p‖ ≤ F.period^J)
    (ha : Trace.Range.Available K N J B R ρ F b ε) :
    Layout.Context K N J B u.n p R ρ F b ε u.entrance := by
  have hh : 1 ≤ J := by omega
  have hs : Trace.Range.Scope N d J J :=
    ⟨hh,le_rfl,pow_le_pow_right₀ (Nat.one_le_cast.mpr hh) hd⟩
  refine Trace.Range.build hs hF ha u.cut ?_
  have ht := Lag.Band.below_top F (delay J j v) J
  rw [Layout.size,Nat.cast_mul,Nat.cast_pow,← hF]
  have hl : (7:ℝ) ≤ J := by exact_mod_cast hj
  linarith only [hp,ht,mul_le_mul_of_nonneg_right hl (pow_pos F.period_pos J).le]

end Segment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
