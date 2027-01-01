module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked.Assignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked.Close

/-! Read the exact labelled activity on a pair of rotated supports at a common real amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked


open Finset
open scoped Classical
open Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Slot (price)
open Support (Fiber)
open Precision.Seed (Bare Mark)
open Precision.Seed.Bare (track)

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ a : Wide}
    {X Y : Finset Site} {g : Group3}
    {D : Bare F u r X η θ B} {E : Bare F u r Y η θ B}
    {n k : ℕ}

open Support (Space)
open Precision.Seed (choice background choice_singleton choice_product_eq splitEquiv
  assigned rest polynomial initial augmented activity augment)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Recovery.Letter.Restart.Symmetry (point_linear embed_site point_linear_apply)
variable {X' Y' : Finset Site} {l l' : ℕ}
    {A V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Source F u r θ V)
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U : Site → A → Space F (r/2) r {0}) (v : V)
    {c : ↥X → A} {c' : ↥Y → A} {β : Group3 →* Equiv.Perm A}
    (e : X.image (site g.1) = Y)
    (hv : ∀ x a, Paired θ g (J x a v) (J (site g.1 x) (β g a) v))
    (hu : ∀ x a, Paired θ g (U x a) (U (site g.1 x) (β g a)))
    (hc : ∀ i : ↥X, ∀ j : ↥Y, j.val = site g.1 i.val → c' j = β g (c i))

open Precision.Seed (Rows Small allowance joint_size factor_nonneg absolute initial_registered)

variable [Fintype A] (W : Site → A → Space F (r/2) r {0})
    {t K C L α : ℝ}

include e hc

set_option maxHeartbeats 1400000 in
theorem activity_turn (h : Turn.Seed.Moves g D E) (hx : X.Nonempty)
    (hb : allowance θ (K+C) ≤ B) (hr : Rows S J U W K C t)
    (hs : Precision.Seed.Small A (Start.factor B (θ.val-η.val)) (max 1 L) α t) (hv : ‖v‖ ≤ L*‖t‖)
    (hj : ∀ x a, Paired θ g (augmented J U W t x a (t,v))
      (augmented J U W t (site g.1 x) (β g a) (t,v)))
    (hw : ∀ x a, Paired θ g (W x a) (W (site g.1 x) (β g a))) :
    Paired η g (activity D S J U W t v c) (activity E S J U W t v c') := by
  have hy : Y.Nonempty := e ▸ hx.image _
  have hz := joint_size (joint_size hv)
  have hf := factor_nonneg (Start.factor_one D.one (sub_pos.mpr D.room))
  have ht := (mul_le_mul_of_nonneg_left hz hf).trans hs.1
  refine value_turn h (augment S) e
    (initial_turn (augment S) (augmented J U W t) W (t,v) e hj hw hc) t ?_ ?_
  · exact (absolute (initial_registered (augment S) (augmented J U W t) W D c) (hr.bound.cost hx D hb c) ht).1.of_norm
  exact (absolute (initial_registered (augment S) (augmented J U W t) W E c') (hr.bound.cost hy E hb c') ht).1.of_norm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked
end
