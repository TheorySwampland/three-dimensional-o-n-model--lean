module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Erase

/-! The signs are attached only to the ordinary legs. Rotating
an entire packet then recovers the state of the turned family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Mark
open Recovery.Letter.Restart.Symmetry (Group3)

variable {κ : Type} [Fintype κ] {b : Book κ}
    {F : Frame κ} {L : Space ℝ →ₗ[ℝ] ℝ} {D : Module.End ℝ (κ → ℝ)}
    (g : Group3) (ha : Fit F) (he : F.ends = b.ends)
    (hd : ∀ y, gram F L (D y) = y) (hs : Similar L)
    (hc : Coherent b) (hg : ∀ x, L (spatial g.1 x) = L x)
    {w : Family} (hw : Legal F.protect F.ratio.val w.2)

include ha he hd hs hc hg hw

theorem edited_turn :
    spatial g.1 (b.edited L D F w (token ℝ ∘ Orbit.recolor g.2)) =
      b.state L D F (family g w) := by
  have h := (b.edited_evaluates L D (token ℝ ∘ Orbit.recolor g.2) ha hw).image
    (spatial g.1).toMonoidHom (R' := b.rule L D F.ratio (token ℝ))
    (injective g) (within g _ _) (by
      intro i _ y
      rcases i with z | ⟨z,r,n⟩
      · change _ = spatial g.1 (token ℝ (Orbit.recolor g.2 z) * y)
        rw [map_mul,spatial_token]
        rfl
      exact (packet_turn he hd hs hc hg F.ratio (z,r) y (n+1)).symm)
  rw [← nodes] at h
  exact h.unique (b.evaluates L D ha (legal g hw)) ha.one F.ratio_ge

theorem printed_turn (hi : Orbit.Invariant b ℝ) (hk : Keeps L g.2)
    {R : Family → ℝ} (hr : b.Printed L D F R) (ht : F.Tuned w) :
    R w = Orbit.polarity g.2 w * R (family g w) := by
  rw [b.state_eq L D hr hw ht,b.state_eq L D hr (legal g hw) (tuned g ht),
    ← hk (b.state L D F w),Book.edited_sign ha hw he hd hs hi hk,
    b.edited_polarity L D ha hw,map_smul,smul_eq_mul,
    ← edited_turn g ha he hd hs hc hg hw,hg]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
