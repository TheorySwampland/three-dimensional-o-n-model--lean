module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Packet
import Mathlib.Tactic.Linarith

/-! A magnetic contact has radius at most its own unit. Any ball separated from the cut by its full contact radius has a constant side throughout that contact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Clear

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Ratio Fragment triangle of_fit)
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {O Y : Flow.Family} {u : ℝ}
    {g : Flow.Sphere} {n : ℕ} {a : Fin O.1}

open Network.Flow.Room (socket LocalAt)
variable {N : Tuning κ} {x : Item} {y : Point 2}

theorem pit_le (q : Flow.Sphere) (F : Frame κ) (N : Tuning κ) :
    F.pit N q ≤ q.2.val := by
  change (F.period^(N.core+N.hollow))⁻¹*q.2.val ≤ _
  exact mul_le_of_le_one_left q.2.property.le
    (inv_le_one_of_one_le₀ (one_le_pow₀ F.period_gt.le))

theorem contact_le (hf : Fit F) (hy : radius (y-x.center) ≤ F.pit N (socket x)) :
    radius (y-x.center) ≤ F.protect*x.last F.ratio.val :=
  le_trans (hy.trans (pit_le _ _ _)) ((x.first_le (of_fit hf).large.le).trans
    (le_mul_of_one_le_left (x.last_pos (of_fit hf).large.le).le (of_fit hf).one))

theorem pit_hit (hf : Fit F) (hy : radius (y-x.center) ≤ F.pit N (socket x))
    (hs : LocalAt F.protect F.ratio.val g x) : hit y g = true := by
  rw [hit,decide_eq_true_eq]
  unfold LocalAt at hs
  linarith only [hs,contact_le hf hy,triangle y x.center g.1]

theorem pit_miss (hf : Fit F) (hy : radius (y-x.center) ≤ F.pit N (socket x))
    (hs : g.2.val + F.protect*x.last F.ratio.val < radius (x.center-g.1)) :
    hit y g = false := by
  rw [hit,decide_eq_false_iff_not]
  linarith only [hs,contact_le hf hy,triangle x.center y g.1,radius_flip y x.center]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Clear
end
