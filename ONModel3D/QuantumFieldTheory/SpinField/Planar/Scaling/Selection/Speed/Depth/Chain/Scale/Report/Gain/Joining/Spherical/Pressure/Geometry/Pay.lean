module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sum the shape estimates over the first grouping. Each
component pays its own cost even when parent images overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Atlas
open scoped Classical

variable {n b : ℕ} {A : ℝ}


variable {ha : 0 ≤ A}

open Translation.Vacuum

variable {u v : Finset (Object (Cell (n*b)))} {s t : Finset (Cell n)}


variable {J : Type} {hb : 0 < b}


open Real (exp)
variable {k : ℕ} {C D : ℝ}

private theorem projected_eq {X Y : Type} [DecidableEq Y] (p : X → Y) (i : Object X) :
    Fusion.projected id p i = (regionOf i).image p := by
  unfold Fusion.projected regionOf
  exact congrArg (fun d => @Finset.image X Y d p (region id i)) (Subsingleton.elim _ _)

def total {X : Type} (t : Finset (Object X)) : ℕ :=
  ∑ i ∈ t, Fusion.degree Finset.card i

theorem Price.pay (h : Price n b ha hb k C D) {i : Object (Cell (n*b))}
    (hi : i ∈ atoms (blocks (contact (n*b) A ha)) (active (n*b) A ha)) :
    (4*(k:ℝ)+2)*(Fusion.projected id (Cell.parent hb) i).card +
      (C+2)*(Fusion.degree Finset.card i:ℝ) ≤ (Fusion.degree (rate k) i:ℝ)+D := by
  have ht : (contact (n*b) A ha).Connected (regionOf i) :=
    region_connected active_connected hi
  have hs : ((regionOf i).card:ℝ) ≤ Fusion.degree Finset.card i :=
    Nat.cast_le.mpr (Fusion.region_size (U := id) (fun _ _ => le_rfl) i hi)
  rw [projected_eq,degree_mul,Nat.cast_mul]
  linarith only [h.support _ ht,mul_nonneg (sub_nonneg.mpr h.spare) (sub_nonneg.mpr hs)]

private theorem output_size {X Y : Type} (p : X → Y) (w : Finset (Object X)) :
    (output p w).card ≤ ∑ i ∈ w, (Fusion.projected id p i).card := card_biUnion_le

theorem Price.output (h : Price n b ha hb k C D)
    (hu : u ∈ source n b A ha) (hs : s ⊆ output (Cell.parent hb) u) :
    (4*(k:ℝ)+2)*s.card + (C+2)*(total u:ℝ) ≤
      ((∑ i ∈ u, Fusion.degree (rate k) i : ℕ):ℝ)+u.card*D := by
  have ht := mem_powerset.mp (mem_filter.mp hu).1
  have he := sum_le_sum (s := u) fun i hi => h.pay (ht hi)
  have hm : (s.card:ℝ) ≤ ∑ i ∈ u, ((Fusion.projected id (Cell.parent hb) i).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card hs).trans (output_size _ _))
  unfold total
  rw [Nat.cast_sum,Nat.cast_sum]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) le_rfl) ?_
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_sum] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
