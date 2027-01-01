module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Available
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Compatible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Slice

/-! Projection of a weighted representative realizes both ordinary fields at every dyadic width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Filter Module Joint Joint.Arc
open Letter.Period Letter.Period.Magnetic
open Direction (width width_le)
open scoped Topology

variable {κ τ : Type} {F : Frame κ} {H : Frame τ} {o : F.Tables} {p : H.Tables}
    (t : Gain H p) {r : ℕ} {ρ K ρ' K' β : ℝ} {w : Wide} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hβ : 0 < β) (hb : β ≤ 1)

open Direction (Representative)
open Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open Magnetic.Germ (sample)

variable {Z : Fin r → MvPowerSeries (Fin r) ℝ} {M : ℕ}
    {X Y : Family → MvPowerSeries (Fin r) ℝ}
    {d e : Direction (Fin r) (Space F H)}
    (a : Compatible d e (t.project F)) (z : Representative d)

theorem project_sample (η : Wide) (x : (Fin r → ℝ) → Space F H)
    (hx : AnalyticAt ℝ x 0) (ht : ∀ i, sample Z M (fun z => x z i) =
      reduce Z M (Sum.elim (scaled F X η.val) (scaled H (t.raised Y) η.val) i))
    (i : F.Tone ⊕ H.Tone) :
    sample Z M (fun z => t.project F (x z) i) =
      reduce Z M (Sum.elim (scaled F X η.val) (scaled H Y η.val) i) := by
  obtain ⟨hl,hr⟩ := components ht
  cases i with
  | inl i =>
    simp only [← left_apply,t.project_left]
    exact hl i
  | inr i =>
    simp only [← right_apply,t.project_right]
    exact t.down_sample (η := η) ((right.analyticAt _).comp hx) hr i

set_option maxHeartbeats 2800000 in
theorem projected (ht : ∀ k i, z.value Z M k (Table.eval i) = reduce Z M
    (Sum.elim (scaled F X (Joint.Arc.band w hβ hb k).val) (scaled H (t.raised Y) (Joint.Arc.band w hβ hb k).val) i))
    (k : ℕ) (i : F.Tone ⊕ H.Tone) :
    (a.push z).value Z M k (Table.eval i) = reduce Z M
      (Sum.elim (scaled F X (Joint.Arc.band w hβ hb k).val) (scaled H Y (Joint.Arc.band w hβ hb k).val) i) := by
  have hx : ∀ j, sample Z M (fun x => z.table k x j) =
      reduce Z M (Sum.elim (scaled F X (Joint.Arc.band w hβ hb k).val)
        (scaled H (t.raised Y) (Joint.Arc.band w hβ hb k).val) j) := by
    simpa only [Representative.value,Function.comp_def,Table.eval_apply,sample] using ht k
  simpa only [Representative.value,Compatible.push,Function.comp_def,Table.eval_apply,sample]
    using project_sample t (X := X) (Y := Y) (Z := Z) (M := M)
      (Joint.Arc.band w hβ hb k) (z.table k) (z.analytic k) hx i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
