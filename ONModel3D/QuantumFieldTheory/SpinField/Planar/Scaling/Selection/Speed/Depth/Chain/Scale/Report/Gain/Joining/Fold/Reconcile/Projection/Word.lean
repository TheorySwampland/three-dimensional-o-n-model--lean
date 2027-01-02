module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Order
import Mathlib.Tactic.Positivity

/-! Identify the unweighted scalar of each sampled word at its own time.
The empty word is treated separately since it has no label in the
normalized table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Network
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open scoped Classical Topology _root_.Ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type} {F : Frame κ}
open PowerSeries Meet Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {v : Flow.Family} {t : F.Tone} {i n : ℕ}

theorem exists_tone (hv : v.1 ≠ 0) (hl : Flow.Legal F.protect F.ratio.val v.2)
    (ht : F.Tuned v) :
    ∃ t : F.Tone, t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v := by
  let a := Flow.step F.period F.period_pos (-Flow.period F.ratio.val F.period v)
  exact ⟨⟨⟨_,(Flow.legal_scale a _).mpr hl,Flow.shrink_breadth F.ratio_ge F.period_gt hv⟩,
    Flow.Slot.tuned_shrink F (a := a) (p := -Flow.period F.ratio.val F.period v) rfl ht⟩,rfl⟩

theorem words_empty (o : F.Tables) (u : Wide) (l : ℕ)
    (θ : X → ℤ → Table.Map F.Tone) (x : X) (hv : v.1 = 0) :
    words o u l θ x v = C 1 := by
  simp only [words,byPeriod,Flow.value,ite_eq_left hv,jet_const]

theorem label_load (u : ℝ) (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v) :
    Layer.load F u t = Flow.load F.ratio.val F.cost u v := by
  rw [Layer.load,ht,Flow.shrink,Flow.load_scale]

theorem word_coord (o : F.Tables) (u : Wide) (l s : ℕ)
    (R : Family ℕ X (Sequence (X × (Y →L[ℝ] ℝ)))) (p : Family ℕ X (Table.Map F.Tone))
    (x : X) (hi : i ≤ n) (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v) :
    coeff i (words o u l (Lag.Clock.sample R p s n) x v) =
      Layer.load F u.val t * Lag.Clock.signed R p
        (Flow.period F.ratio.val F.period v - (((l+1)*F.long:ℕ):ℤ)) s i (fun _ => x) t := by
  let T := Flow.period F.ratio.val F.period v - (((l+1)*F.long:ℕ):ℤ)
  let L : Table.Map F.Tone →L[ℝ] ℝ := Layer.load F u.val t • Table.eval t
  have hv : v.1 ≠ 0 := by
    have h := Flow.label_nonempty t.val
    rw [ht] at h
    exact h
  have he : (fun z => byPeriod o u l (Lag.Clock.sample R p s n z) v) =
      L ∘ (Lag.Clock.signed R p T s).partialSum (n+1) := by
    funext z
    rw [byPeriod,Flow.value,ite_eq_right hv,← ht,Flow.out_apply,F.put_apply]
    change _ = Layer.load F u.val t * _
    rw [label_load u.val ht]
    rfl
  rw [words,he,jet_linear L _ hi]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
