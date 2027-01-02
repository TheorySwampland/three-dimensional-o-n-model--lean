module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Segment

/-! Relate the integer cut, the physical level and its true signed radius without replacing the period by a rounded power. -/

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


def entrance := scale F (delay J j v+u.n*F.long) J

theorem full :
    Layout.level F.ratio u.entrance u.n = scale F (delay J j v) J :=
  Lag.Axis.spread ..

theorem label :
    u.entrance.val*F.ratio.val^u.n = F.period^v*F.period^j := by
  rw [mul_comm,← u.exact]
  exact congrArg Subtype.val u.full

theorem upper (hB : F.ratio.val = (B:ℝ)) :
    u.entrance.val ≤ B*(J:ℝ)^d := u.cut.stop.le.trans_eq (by rw [hB])

theorem volume (hB : F.ratio.val = (B:ℝ)) (hF : F.period = (width m:ℝ)) :
    (B:ℝ)^u.n*u.entrance.val ≤ (width m:ℝ)^J := by
  rw [← hB,← hF]
  exact (u.cut.volume (Fin.last u.n)).2

theorem field (f : Spacing → κ → ℕ → ℝ) (A : ℝ)
    (hc : ∀ q : Fin (u.n+1), ∀ z o, o ≤ i →
      |f (scale F (Lag.Band.rung F (delay J j v) u.n q) J) z o| ≤ A) :
    ∀ t ≤ u.n, ∀ z o, o ≤ i → |f (Layout.level F.ratio u.entrance t) z o| ≤ A := by
  intro t ht z o ho
  let q : Fin (u.n+1) := ⟨t,Nat.lt_succ_of_le ht⟩
  change |f (Layout.level F.ratio (scale F (delay J j v+u.n*F.long) J) q.val) z o| ≤ A
  rw [Lag.Band.level_eq]
  exact hc q z o ho

end Segment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
