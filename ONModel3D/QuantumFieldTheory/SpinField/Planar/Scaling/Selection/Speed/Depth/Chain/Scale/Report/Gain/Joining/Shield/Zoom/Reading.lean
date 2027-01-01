module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Widen

/-! The unscaled graph average is bounded at its actual evaluation
width. The same value gives the reading after tightening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open MeasureTheory Network Network.Flow
open Finset
open Frontier.Letter
open Frontier.Letter.Pairing (Realized identityLayout single_price family_eq)
open Acceleration.Support (Carrier Fiber)
open UniqueCFT.Report (Law)
open scoped Classical

variable {κ Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {μ : Measure Ω} {Q : Ω → I → Law Z} {g : (I → Z) → ℝ}
    {η a θ : Wide} {c u r y : ℝ} {n l : ℕ} {w : Flow.Family} {X : Finset Site}

theorem widen {f : Fin n → Flow.Family} (ha : η.val ≤ a.val)
    (h : Realized F η c μ Q g l f y) : Realized F a c μ Q g l f y := by
  obtain ⟨J,z,L,K,W,U,hj,h₀,hl,hg,ht,hi,hu,hy⟩ := h
  have he := mul_le_mul_of_nonneg_right ha (gapRate_pos F.ratio.val).le
  exact ⟨J,z,L,K,W,U,hj,widen_control h₀ he,hl,hg,
    fun i => widen_tree h₀ he (ht i),hi,hu,hy⟩

theorem graph_bound (hu : u ≤ 2) (hw : Acceleration.Support.Carrier F u r X w)
    (hg : ∀ v, |g v| ≤ 1) (h : Realized F η c μ Q g l (fun _ : Fin 1 => w) y) :
    |y| ≤ Slot.price F η.val w := by
  let p : Fiber F u r X := ⟨w,hw⟩
  change Realized F η c μ Q g l (fun _ : Fin 1 => p.val) y at h
  rw [← family_eq p] at h
  obtain ⟨J,z,L,K,W,U,_,hc,hl,hg',ht,hi,_,rfl⟩ := h
  exact (Precision.Forest.joint_bound (identityLayout F u r X) (fun _ => p) U
    hc hu hl hg' ht hi Q J z hg).trans_eq (single_price p η)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
