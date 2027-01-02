module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Read.Word

/-! Recover every measured coefficient from one affine chart reading. The constant part is retained only at order zero, including diagrams outside the measured tone set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Read

open Network Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)
open Network.Flow (Frame Wide)
open PowerSeries
open Reconcile.Projection (jet jet_const jet_linear label_load)
open scoped Classical Topology

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Frame κ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : ℕ} {t : F.Tone} {v : Flow.Family}
    (o : F.Tables) (u : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (p : Family ℕ X (Table.Map F.Tone)) (s n : ℕ) (x : X)

def scalar (o : F.Tables) (u : Wide) (v : Flow.Family) (z : Table.Map F.Tone) :=
  Flow.value F.cost F.period_pos (F.put o u.width z) u.width v

def layer (o : F.Tables) (u : Wide) (v : Flow.Family) (i : ℕ) (z : Table.Map F.Tone) :=
  if i = 0 then scalar o u v z else scalar o u v z - scalar o u v 0

theorem scalar_out (v : Flow.Family)
    (hv : ¬∃ t : F.Tone, t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v)
    (z : Table.Map F.Tone) :
    scalar o u v z = Flow.value F.cost F.period_pos o u.width v := by
  rw [scalar,Flow.value,Flow.value,F.out_put o u.width z hv]

theorem scalar_in (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v)
    (z : Table.Map F.Tone) : scalar o u v z = Layer.load F u.val t * z t := by
  have hv : v.1 ≠ 0 := by
    have h := Flow.label_nonempty t.val
    rw [ht] at h
    exact h
  rw [scalar,Flow.value,ite_eq_right hv,← ht,Flow.out_apply,F.put_apply,label_load u.val ht]
  rfl

theorem coeff_word (a : ℤ) (v : Flow.Family) (hi : i ≤ n) :
    coeff i (word o u R p s n x a v) = layer o u v i
      (Lag.Clock.signed R p (Flow.period F.ratio.val F.period v + a) s i (fun _ => x)) := by
  by_cases h : ∃ t : F.Tone, t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v
  · obtain ⟨t,ht⟩ := h
    rw [coordinate o u R p s n x a hi ht,layer,scalar_in o u ht,scalar_in o u ht]
    change _ = if i = 0 then _ else _ - Layer.load F u.val t * (0:ℝ)
    rw [mul_zero,sub_zero,ite_self]
  have he : word o u R p s n x a v = C (Flow.value F.cost F.period_pos o u.width v) := by
    unfold word
    have hv : (fun z => atTime o u R p s n z a v) =
        (fun _ => Flow.value F.cost F.period_pos o u.width v) := by
      funext z
      exact scalar_out o u v h _
    rw [hv,jet_const]
  rw [he,coeff_C,layer,scalar_out o u v h,scalar_out o u v h,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Read
end
