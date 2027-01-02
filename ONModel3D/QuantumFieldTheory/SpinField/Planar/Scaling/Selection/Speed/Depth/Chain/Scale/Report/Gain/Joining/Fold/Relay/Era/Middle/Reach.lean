module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Zone

/-! Use the last panel to fit the original insertion and to protect the exact signed radius against every outside mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Critical Filter Network
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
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

variable (h : Layout.Context K N J B u.n p R ρ F b ε u.entrance)

include h

theorem site (hj : j ≤ J) :
    StatisticalMechanics.move p (box (j^2)) ⊆ Layout.domain m J := by
  have hz := h.plan.zone u.n le_rfl
  intro a ha
  apply hz.placed.fits (hz.placed.initial_inside hz.inserted)
  exact (mem_move_box _ _ _).mpr (((mem_move_box _ _ _).mp ha).trans
    (Nat.cast_le.mpr (Nat.pow_le_pow_left hj 2)))

theorem clearance {a : Site} (ha : F.period^v * F.period^j ≤ ‖p-a‖) :
    4*(Layout.height R (Layout.level F.ratio u.entrance u.n):ℝ) ≤ ‖p-a‖ := by
  have hz := (zone h).2
  rw [← h.plan.ratio, u.label] at hz
  exact hz.trans ha

theorem start (hF : F.period = (width m:ℝ)) (hj : 1 ≤ J) (hd : 4*N+8 ≤ d) :
    (J:ℝ)^(4*N+8) ≤ u.entrance.val ∧
      (B:ℝ)^u.n*u.entrance.val ≤ (width m:ℝ)^J :=
  ⟨(pow_le_pow_right₀ (Nat.one_le_cast.mpr hj) hd).trans u.cut.start.2,
    u.volume h.plan.ratio hF⟩

end Segment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
