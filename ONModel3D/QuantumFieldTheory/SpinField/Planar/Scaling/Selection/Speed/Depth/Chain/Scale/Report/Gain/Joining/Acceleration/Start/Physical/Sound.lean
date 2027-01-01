module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Valid

/-! Changing the numerical allowance preserves geometric admissibility. Test against the original frame before using its printed density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Physical

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {q q' : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

theorem sound (h : Ample F T F.bound) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (h₁ : G.period = F.period) (h₂ : G.long = F.long) (h₃ : G.protect = F.protect)
    (hi : Passage.SiteInput G T K u r X w q) :
    SoundAt F T F.bound (w,q) := by
  have ht : G.Tuned w := hi.sound.proper.tuned
  have hk : ∃ m : ℤ, q.2.val = G.period^m := hi.sound.power
  have hh := hi.entry
  simp only [Frame.Tuned,Frame.octave,h₁] at ht
  rw [h₁] at hk
  have hr : G.ratio = F.ratio := by simp only [Frame.ratio,h₁,h₂]
  have he : G.finer T.finer = F.finer T.finer := by simp only [Frame.finer,h₁]
  rw [hr,h₃,he] at hh
  exact h.soundAt hf hp hk ht hh

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
