module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Filter

/-! The two pieces of a concentric chain keep their exact radii and leg indices under a signed motion, including when one of the two pieces is empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open Room (tag)

theorem lowItem (B : ℝ) (q : Flow.Sphere) (i : Item) :
    Flow.lowItem B (R.sphere q) (R.item i) = R.item (Flow.lowItem B q i) := by
  rcases i with i|⟨x,p,n⟩
  · rfl
  change Flow.lowItem B (R.sphere q) (.inr (R.point x,p,n)) = _
  by_cases h : x = q.1
  · subst x
    simp only [Flow.lowItem,Sum.map_inr,sphere,ite_true]
    rfl
  have he : R.point x ≠ (R.sphere q).1 := fun hh => h (R.injective hh)
  simp only [Flow.lowItem,Sum.map_inr,ite_eq_right he,ite_eq_right h]
  rfl

theorem highItem (B : ℝ) (hB : 0 < B) (q : Flow.Sphere) (i : Item) :
    Flow.highItem B hB (R.sphere q) (R.item i) = R.item (Flow.highItem B hB q i) := by
  rcases i with i|⟨x,p,n⟩
  · rfl
  change Flow.highItem B hB (R.sphere q) (.inr (R.point x,p,n)) = _
  by_cases h : x = q.1
  · subst x
    simp only [Flow.highItem,Sum.map_inr,sphere,ite_true]
    rfl
  have he : R.point x ≠ (R.sphere q).1 := fun hh => h (R.injective hh)
  simp only [Flow.highItem,Sum.map_inr,ite_eq_right he,ite_eq_right h]
  rfl

theorem inner (B : ℝ) (q : Flow.Sphere) (w : Flow.Family) :
    innerPart B (R.sphere q) (R.family w) = R.family (innerPart B q w) := by
  rw [innerPart,innerPart,R.map_sift (R.low q)]
  exact R.map_each (R.lowItem B q) _

theorem outer (B : ℝ) (hB : 0 < B) (q : Flow.Sphere) (w : Flow.Family) :
    outerPart B hB (R.sphere q) (R.family w) = R.family (outerPart B hB q w) := by
  rw [outerPart,outerPart,R.map_sift (R.high B q)]
  exact R.map_each (R.highItem B hB q) _

theorem drop (h : tag (w,q) ∈ F.blocked) :
    (F.dropped (tag (R.family w,R.sphere q))).1 = R.family (F.dropped (tag (w,q))).1 := by
  change unmark F.ratio.val F.ratio.property (F.gate (tag (R.family w,R.sphere q)))
    (R.family w) = R.family (unmark F.ratio.val F.ratio.property (F.gate (tag (w,q))) w)
  rw [R.gate h,unmark,unmark,R.inner,R.outer,R.join]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
