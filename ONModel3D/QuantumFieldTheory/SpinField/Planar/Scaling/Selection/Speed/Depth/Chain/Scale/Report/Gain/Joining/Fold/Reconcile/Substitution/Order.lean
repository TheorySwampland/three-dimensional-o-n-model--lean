module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Absolute.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Short

/-! Extend the measured reader by the original reordered chart value on the remaining words. Thus the number of legs requiring a comparison is fixed, even on a long program. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Substitution

open Critical Reference Network Finset WordJet PowerSeries
open Flow.Mark (Book Leg)
open Contact (Words probe marks)
open Magnetic.Word.Geometry (Ready scene)
open Lag (replace)
open Rebase (probeAt)
open Survey (Index)
open Real (exp)
open scoped Classical

variable {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}
    {s j s' l k : ℕ} {ε : ℝ}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {T : FormalMultilinearSeries ℝ X X} {x : X}

def moved (t : F.Tone) (l : ℕ) (z : Network.Flow.Mark.Leg) : Signal.Mark :=
  (Collision.cell (Signal.step F l) (z.1 - Signal.shift F.ratio.val (scene t)),
    ⌊z.2.1.val / (Signal.step F l).val⌋₊,z.2.2)

theorem ordered (b : Book κ) (hu : Ready ε t l u) :
    (marks b t l u).Perm ((u.map (Absolute.labels b t)).toList.map (moved t l)) := by
  rw [marks,Short.code,← Multiset.coe_eq_coe,← Multiset.map_coe,← Multiset.map_coe,
    Multiset.coe_toList,Multiset.coe_toList,Multiset.map_map]
  refine Multiset.map_congr rfl fun z hz => ?_
  rw [Short.mark_eq b.unit _ t z (hu.safe.allowed z hz)]
  simp only [moved,Function.comp_apply,Absolute.labels,Book.labels,Cut.label_loc,Cut.label_color,
    Signal.place]

def remaining (p : ℕ → ℕ → List Signal.Mark → X → Direction) (s l : ℕ)
    (t : F.Tone) (T : FormalMultilinearSeries ℝ X X) (x : X) (w : Multiset Network.Flow.Mark.Leg) :=
  replace T (p s l (w.toList.map (moved t l))) x

theorem untouched (h : ∀ y z, List.Perm y z → p s l y = p s l z)
    (hu : Ready ε t l u) :
    remaining p s l t T x (u.map (Absolute.labels b t)) = probeAt b p s l t T x u := by
  rw [remaining,← h _ _ (ordered b hu)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Substitution
end
