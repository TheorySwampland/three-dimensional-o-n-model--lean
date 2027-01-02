module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Word

/-! Read each ordinary diagram at the time determined by its own breadth, including a signed base offset. The empty word keeps unit mass. -/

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

def atTime (a : ℤ) (v : Flow.Family) :=
  Flow.value F.cost F.period_pos
    (F.put o u.width (Lag.Clock.sample R p s n x
      (Flow.period F.ratio.val F.period v + a))) u.width v

def word (a : ℤ) (v : Flow.Family) : PowerSeries ℝ :=
  Reconcile.Projection.jet (fun z => atTime o u R p s n z a v) x

theorem empty (a : ℤ) (hv : v.1 = 0) : word o u R p s n x a v = C 1 := by
  simp only [word,atTime,Flow.value,ite_eq_left hv,jet_const]

theorem coordinate (a : ℤ) (hi : i ≤ n)
    (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v) :
    coeff i (word o u R p s n x a v) =
      Layer.load F u.val t * Lag.Clock.signed R p
        (Flow.period F.ratio.val F.period v + a) s i (fun _ => x) t := by
  let b := Flow.period F.ratio.val F.period v + a
  let L : Table.Map F.Tone →L[ℝ] ℝ := Layer.load F u.val t • Table.eval t
  have hv : v.1 ≠ 0 := by
    have h := Flow.label_nonempty t.val
    rw [ht] at h
    exact h
  have he : (fun z => atTime o u R p s n z a v) =
      L ∘ (Lag.Clock.signed R p b s).partialSum (n+1) := by
    funext z
    rw [atTime,Flow.value,ite_eq_right hv,← ht,Flow.out_apply,F.put_apply]
    change _ = Layer.load F u.val t * _
    rw [label_load u.val ht]
    rfl
  rw [word,he,jet_linear L _ hi]
  rfl

theorem at_arm (l : ℕ) :
    word o u R p s n x (-(((l+1)*F.long:ℕ):ℤ)) =
      Reconcile.Projection.words o u l (Lag.Clock.sample R p s n) x := by
  funext w
  simp only [word,atTime,Reconcile.Projection.words,Reconcile.byPeriod,sub_eq_add_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Read
end
