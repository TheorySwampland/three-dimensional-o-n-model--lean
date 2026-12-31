module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Panel

/-! Recover a graph's retained coordinate directly from the radial
state seen by all exterior ladder readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Panel

open Network Network.Flow Network.Flow.Slot

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (m : Panel h p H U)

theorem evaluate (z : Mass F u) (x : H)
    (hz : ∀ j, m.r ((m.a • h.advance j) z) =
      (m.a*γ)^(j+1) • m.g ((Channel.rest m.t m.f m.g m.D ^ j) (m.t x))) :
    m.Q z = m.π x := by
  let w := relay h m.a m.v m.r z
  have ha := (mul_pos m.positive h.radius).le
  apply m.injective
  change m.i (-m.π (state ((m.a*γ) • m.t) m.f m.g m.D w 0)) = _
  rw [map_neg]
  refine incoming_project m.control ha m.radius m.split x w ?_
  intro j
  unfold w
  rw [← m.denominator_base,relay_equation h m.v m.r m.a m.invertible,Line.move_apply,sub_zero]
  have ht := positive_causal h m.a
  have hs := incoming_causal m.control ha m.radius
  rcases le_or_gt j 0 with hj|hj
  · rw [ht.before _ hj,hs.before _ hj,map_zero,map_zero]
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = (n:ℤ)+1 := ⟨j.toNat-1,by omega⟩
  rw [ht.single,hs.single,hz,_root_.smul_apply,map_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Panel
end
