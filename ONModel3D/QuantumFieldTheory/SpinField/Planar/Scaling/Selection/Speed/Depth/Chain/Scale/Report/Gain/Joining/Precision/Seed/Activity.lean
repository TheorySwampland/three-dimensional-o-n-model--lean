module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Unmarked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Neighborhood

/-! A labelled activity on each microscopic support. Its exact
letter sum is the original insertion series with the original
parameter, and its price is uniform over all supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Acceleration.Start (includeCell)
open Network.Flow.Slot (price price_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y Z : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

open Acceleration.Start (Source)
open Finset

variable {A V : Type} [Fintype A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Source F u r θ V} {J : Site → A → V →L[ℝ] Space F (r/2) r {0}}
    {U W : Site → A → Space F (r/2) r {0}} {K C t a L : ℝ}

def activity (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (v : V) :
    Activity A (Space F u r X) X := fun i =>
  value (D.recipe (augment S)) (initial (augment S) (augmented J U W t) W i) (t,t,v)

omit [NormedSpace ℝ V] in
theorem joint_size {v : V} (hv : ‖v‖ ≤ L*‖t‖) :
    ‖(t,v)‖ ≤ max 1 L * ‖t‖ := by
  rw [Prod.norm_def,max_mul_of_nonneg _ _ (norm_nonneg _),one_mul]
  exact max_le_max le_rfl hv

variable (D : Bare F u r X η θ B) (hx : X.Nonempty)
    (hb : allowance θ (K+C) ≤ B) (h : Rows S J U W K C t)
    (hs : Small A (Acceleration.Start.factor B (θ.val-η.val)) (max 1 L) a t) {v : V} (hv : ‖v‖ ≤ L*‖t‖)
include hx hb h hs hv

set_option maxRecDepth 4096
set_option maxHeartbeats 850000

theorem activity_bound :
    Activity.size (activity D S J U W t v) * Real.exp (a*(X.card-1:ℕ)) ≤
      budget A (Acceleration.Start.factor B (θ.val-η.val)) (max 1 L) * ‖t‖ := by
  have hi := initial_registered (augment S) (augmented J U W t) W D
  have hc := h.bound.cost hx D hb
  have hT := Acceleration.Start.factor_one D.one (sub_pos.mpr D.room)
  have hu := hs.initial (P := initial (X := X) (augment S) (augmented J U W t) W)
    (R := D.recipe (augment S)) (cut := flag F u r X) (X := X) (joint_size hv) hx hi hc hT
  refine le_trans ?_ hu
  unfold Activity.size
  apply le_of_eq
  refine congrArg (· * _) (Finset.sum_congr ?_ (fun _ _ => rfl))
  ext i
  simp

theorem activity_sum (hd : D.Located) :
    ∑ i, activity D S J U W t v i = ∑' n, (D.unmarked.recipe S).series n (fun _ => (t,v)) := by
  have hz := joint_size (joint_size hv)
  have hf := factor_nonneg (Acceleration.Start.factor_one D.one (sub_pos.mpr D.room))
  have hi := initial_registered (augment S) (augmented J U W t) W D
  have hc := h.bound.cost hx D hb
  have ht := (mul_le_mul_of_nonneg_left hz hf).trans hs.1
  have hu := sum_value (P := initial (X := X) (augment S) (augmented J U W t) W)
    (X := X) (S := D.unmarked.recipe (augment S)) (R := D.recipe (augment S))
    (cut := flag F u r X) (z := (t,t,v)) (C := Acceleration.Start.factor B (θ.val-η.val))
    (D.embeds (augment S) (D.agrees hd)) (by
      intro l m y
      refine Eq.trans ?_ (h.clears D l m y)
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i
      simp) hi hc ht
  refine Eq.trans ?_ (hu.trans ?_)
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp
  exact tsum_congr fun _ => augment_series S D.unmarked t (t,v) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
