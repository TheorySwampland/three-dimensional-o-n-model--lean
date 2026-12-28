module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Physical.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Physical.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Upper
import Mathlib.Tactic.Abel

/-! Restore the free annulus at the chosen mark, then increase the
exterior radii. The upper comparisons use the opposite monotonicity
step to the full free state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open XY NonGaussian
open Jump (tile mem_tile)
open Scaling.Collision.Fusion (A B)
open Scaling.Collision.Fusion.Estimate (H)
open Arrival (place four four_nonneg)

variable {N L R s t : ℕ} {w z x i : Site} {q : ↥(box N) → ℝ}

theorem transfer {β : ℝ} (hb : 0 ≤ β) (hL : 16 ≤ L) (hr : L + 4 ≤ R)
    (ht : 16*s ≤ t) (hq : Linear.Clear q (w+z) (R*t))
    (hi : i ∈ tile t z) (hx : x ∈ box (s/4)) :
    let G := freeGraph hb (box N)
    let P := place N w
    (∑ u ∈ shell s, ∑ v ∈ shell s, H (freeLaw β (box (L*s))) x u v) ≤
      ∑ u ∈ wide s t z i, ∑ v ∈ wide s t z i,
        four G (P u) (P v) (P i) (P i) q := by
  intro G P
  let f (u : Site) := i-x+u
  have hc : Linear.Clear q (w+(i-x)) (L*s) := by
    rw [show w+(i-x) = w+z+(i-z-x) by abel]
    exact hq.shift (shift_room hr (by omega : s ≤ t) hi hx)
  have hf : Function.Injective f := fun _ _ h => add_left_cancel h
  have hsub : (shell s).image f ⊆ wide s t z i :=
    Finset.image_subset_iff.mpr (fun _ hu => shift_wide ht hi hx hu)
  have hs := Nat.mul_le_mul_right s hL
  have hin : shell s ⊆ box (L*s) :=
    (show shell s ⊆ box (8*s) from Finset.sdiff_subset).trans
      (Critical.Cut.box_subset (by omega))
  have hp (u) (hu : u ∈ box (L*s)) : (P (f u)).val = w+(i-x)+u := by
    have h := hc.room _ hu
    rw [add_assoc] at h
    simp only [P,f,place,dite_eq_left h,add_assoc]
  refine Finset.sum_le_sum_of_injOn f hf.injOn hsub (fun u hu => ?_)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => four_nonneg ..)
  refine Finset.sum_le_sum_of_injOn f hf.injOn hsub (fun v hv => ?_)
    (fun _ _ _ => four_nonneg ..)
  have h := insert_free hb hc (fun u => P (f u)) hp
    (Critical.Cut.box_subset (show s/4 ≤ L*s by omega) hx) (hin hu) (hin hv)
  rwa [show f x = i from sub_add_cancel _ _] at h

theorem coordinates (hr : 6 ≤ R) (hq : Linear.Clear q (w+z) (R*t))
    {u : Site} (hu : u ∈ tile (2*t) z) : (place N w u).val = w+u := by
  have hs := Nat.mul_le_mul_right t hr
  exact place_at hq (Critical.Cut.box_subset (by omega) (mem_tile.mp hu))

theorem pointwise (β : Band) (hs : 0 < s) {U : ℝ}
    (hh : ∀ a b c : Site, (s:ℝ)/2 ≤ dist a b → (s:ℝ)/2 ≤ dist a c →
      H (freeState β) a b c ≤ U)
    (hr : 6 ≤ R) (hq : Linear.Clear q (w+z) (R*t)) (hi : i ∈ tile t z) :
    let G := freeGraph (in_band β.property).1.le (box N)
    let P := place N w
    (∀ u ∈ wide s t z i, response G q (P u) (P i) ≤ NearLeg.factor * A (freeState β) s) ∧
    ∀ u ∈ wide s t z i, ∀ v ∈ wide s t z i, four G (P u) (P v) (P i) (P i) q ≤ U := by
  intro G P
  have hb := (in_band β.property).1.le
  have he := coordinates hr hq (enlarge_tile hi)
  constructor
  · intro u hu
    obtain ⟨hu',hd⟩ := Finset.mem_filter.mp hu
    have h := Arrival.response_le hb hq.upper (place N w u) (place N w i)
    rw [he, coordinates hr hq hu', add_sub_add_left_eq_sub] at h
    exact h.trans (far_ordinary β hs hd)
  intro u hu v hv
  obtain ⟨hu',hd⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv',hd'⟩ := Finset.mem_filter.mp hv
  have h := Arrival.four_le_free hb (place N w u) (place N w v) (place N w i) (place N w i)
  rw [he, coordinates hr hq hu', coordinates hr hq hv', fourPoint_swap] at h
  exact (Sector.residual_mono G hq.upper _ _).trans
    (h.trans (hh _ _ _ (by rwa [dist_add_left]) (by rwa [dist_add_left])))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
