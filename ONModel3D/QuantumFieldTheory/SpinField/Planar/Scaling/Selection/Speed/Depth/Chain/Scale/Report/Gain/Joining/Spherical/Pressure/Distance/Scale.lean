module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Depth
import Mathlib.Tactic.NormNum

/-! The intermediate stopping rule supplies the required parent width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Atlas Geometry Reference.Intermediate
variable {A τ : ℝ} {ha : 0 ≤ A} {J : Type}

theorem at_step (s : Resolution) {N j : ℕ} (hj : j ≤ stop s.k N)
    (q : Labels (s.width (N-j)) s.b ha (zero_lt_one.trans s.hb) J)
    (hb : 3 ≤ s.b) (hA : 16 ≤ A) (ht : 0 ≤ τ) (hs : τ*A ≤ 1/8) (z : Atlas.Space) :
    Reach (q.registration (s.width_pos _) hb hA)
      (Projection.rate (s.width (N-j)*s.b) τ (s.radius N) z)
      (Projection.rate (s.width (N-j)) τ (s.radius N) z)
      (fun i => (q.site i).card) :=
  physical q (s.width_pos _) hb hA ((s.fine_pos N).trans_le (s.fine_le N)) ht hs
    ((div_le_iff₀ (Nat.cast_pos.mpr (s.width_pos _))).mp
      (Projection.Schedule.location s hj (by norm_num : (1:ℝ) ≤ 4))) z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
