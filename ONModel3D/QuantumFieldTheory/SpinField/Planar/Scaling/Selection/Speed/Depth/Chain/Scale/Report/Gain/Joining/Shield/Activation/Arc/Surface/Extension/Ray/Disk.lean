module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Ray.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Ray.Sheet

/-! Use a radius independent of the direction simultaneously for every
word, the inverse Gram matrix, and the varying dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

namespace Ray

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

open Network Network.Flow Network.Flow.Mark
open Scaling.Selection.Letter.Period.Magnetic.Print (change)

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {t : Grade.Gain F o}
    {η : Wide} {Y : U → Table.Map F.Tone} {D : U → ((κ → ℝ) →L[ℝ] κ → ℝ)}
    {δ : U → ℝ} {Δ : ℝ}


theorem inputs (t : Grade.Gain F o) (η : Wide) (hy : AnalyticAt ℝ Y 0)
    (hd : AnalyticAt ℝ D 0) (ha : AnalyticAt ℝ δ 0) (h₀ : δ 0 = Δ) :
    ∃ r > (0:ℝ), ∀ v : U, ‖v‖ ≤ 1 →
      Nonempty (Input t η (fun x : ℝ => Y (x • v)) (fun x : ℝ => D (x • v))
        (fun x : ℝ => δ (x • v)) Δ r) := by
  obtain ⟨a,ha,hdim⟩ := dimension ha h₀
  obtain ⟨b,hb,hV⟩ := matrix hd
  obtain ⟨c,hc,hU⟩ := strong t η hy
  let r := min a (min b c)
  have hr : 0 < r := lt_min ha (lt_min hb hc)
  have hra : r ≤ a := min_le_left ..
  have hrb : r ≤ b := (min_le_right ..).trans (min_le_left ..)
  have hrc : r ≤ c := (min_le_right ..).trans (min_le_right ..)
  refine ⟨r,hr,fun v hv => ?_⟩
  obtain ⟨d,hx,hz⟩ := hdim v hv
  obtain ⟨V,he,hp⟩ := hV v hv r hr hrb
  choose W hu hw using hU v hv
  refine ⟨⟨hr,fun w => narrow hr hrc (W w),V,narrow hr hra d,?_,?_,he,?_,?_,?_⟩⟩
  · exact fun w x h => (narrow_read hr hrc _ h).trans (hu w x (h.trans_le hrc))
  · intro w z h
    rw [narrow_point hr hrc _ h,zero_smul]
    exact hw w z (ball_subset_ball hrc h)
  · rw [zero_smul]
    exact hp
  · exact fun x h => (narrow_read hr hra _ h).trans (hx x (h.trans_le hra))
  intro z h
  rw [narrow_point hr hra _ h]
  exact hz z (ball_subset_ball hra h)

end Ray

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
