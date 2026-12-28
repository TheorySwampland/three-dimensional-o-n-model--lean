module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Free

/-! Use the same pair of endpoints in the finite clock and
the free comparison. The outer ambient volume tends to infinity
only after the mark set and the deletion radius have been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Filter Prediction XY
open Scaling.Collision.Fusion.Estimate (H)
open Critical.Drop (axial)
open Arrival (place)
open scoped Topology

variable {β : ℝ} {s R N : ℕ} {S : Finset Site} {u v : Site}

theorem place_zero (hu : u ∈ box N) : (place N 0 u).val = u := by
  simp [place, hu]

private theorem read_whole (hb : 0 ≤ β) (hS : S ⊆ box N)
    (hu : u ∈ box N) (hv : v ∈ box N) :
    diagonal (freeGraph hb (box N)) 1 S (place N 0) (place N 0 u) (place N 0 v) =
      ∑ x ∈ S, H (freeLaw β (box N)) x u v := by
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [whole_four, place_zero hu, place_zero hv, place_zero (hS hx)]
  rfl

private theorem read_cut (hb : 0 ≤ β) (hN : box R ⊆ box N)
    (hS : S ⊆ box R) (hu : u ∈ box R) (hv : v ∈ box R) :
    diagonal (freeGraph hb (box N)) (restrictRadii (box N) (box R)) S (place N 0)
      (place N 0 u) (place N 0 v) = ∑ x ∈ S, H (freeLaw β (box R)) x u v := by
  have hi (x) (hx : x ∈ box R) : (place N 0 x).val ∈ box R :=
    (place_zero (hN hx)).symm ▸ hx
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [cut_four hb hN (hi u hu) (hi v hv) (hi x (hS hx)),
    place_zero (hN hu), place_zero (hN hv), place_zero (hN (hS hx))]
  rfl

theorem keep_end (β : Band) (hS : S ⊆ box (s/4)) (hR : 16*s ≤ R)
    (hu : u ∈ shell s) (hv : v ∈ shell s) {d M : ℝ} (hd : 0 ≤ d)
    (hm : ∀ᶠ N : ℕ in atTop,
      second (freeGraph (in_band β.property).1.le (box N)) 1 S (place N 0)
        (place N 0 u) (place N 0 v) ≤ M) :
    2 * d * (∑ x ∈ S, H (freeState β) x u v) ≤
      2 * d * (∑ x ∈ S, H (freeLaw β (box R)) x u v) +
        (M + 4 * d^2 * (12 * axial (freeState β) R)) := by
  have hb := in_band β.property
  have hu' := (Finset.mem_sdiff.mp hu).1
  have hv' := (Finset.mem_sdiff.mp hv).1
  have hSR := hS.trans (Critical.Cut.box_subset (show s/4 ≤ R by omega))
  have hs := Critical.Cut.box_subset (show 8*s ≤ R by omega)
  have ht := tendsto_finsetSum S fun x _ => tendsto_fourPoint hb.1.le StatisticalMechanics.eventually_subset_box x x u v
  have he : region 0 R = box R := by ext z; simp only [mem_region, sub_zero]
  have hf := spill_bound hb (o := 0) (x := u) (y := v) (r := 8*s) (R := R)
    (by simpa only [sub_zero] using hu') (by simpa only [sub_zero] using hv') (by omega)
  rw [he] at hf
  have hb' : Tendsto box atTop atTop := tendsto_atTop.2 StatisticalMechanics.eventually_subset_box
  refine le_of_tendsto (tendsto_const_nhds.mul ht) ?_
  filter_upwards [hb'.eventually hf, hm, StatisticalMechanics.eventually_subset_box (box R)] with N h hM hN
  have hi (x) (hx : x ∈ S) : restrictRadii (box N) (box R) (place N 0 x) = 1 :=
    ite_eq_left (by rw [place_zero (hN (hSR hx))]; exact hSR hx)
  have hz := h (place N 0 u) (place N 0 v) (place_zero (hN (hs hu')))
    (place_zero (hN (hs hv')))
  have hh := deletion (freeGraph hb.1.le (box N)) S (place N 0) (place N 0 u) (place N 0 v)
    hd (restrict_nonneg _ _) (restrict_le _ _) hi
    (mul_nonneg (by norm_num) (free_axial_pos hb.1 R).le) hz
  rw [read_whole _ (hSR.trans hN) (hN (hs hu')) (hN (hs hv')),
    read_cut _ hN hSR (hs hu') (hs hv')] at hh
  exact hh.trans (add_le_add_right (add_le_add_left hM _) _)

theorem keep_apart (β : Band) (hS : S ⊆ box (s/4)) (hR : 16*s ≤ R)
    (hu : u ∈ shell s) (hv : v ∈ shell s) {δ d M : ℝ} (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hm : δ * s ≤ dist u v → ∀ᶠ N : ℕ in atTop,
      second (freeGraph (in_band β.property).1.le (box N)) 1 S (place N 0)
        (place N 0 u) (place N 0 v) ≤ M) :
    2 * d * (∑ x ∈ S, apart (δ * s) (freeState β) x u v) ≤
      2 * d * (∑ x ∈ S, H (freeLaw β (box R)) x u v) +
        (M + 4 * d^2 * (12 * axial (freeState β) R)) := by
  by_cases he : δ * s ≤ dist u v
  · simpa only [apart, ite_eq_left he] using keep_end β hS hR hu hv hd (hm he)
  simp only [apart, ite_eq_right he, Finset.sum_const_zero, mul_zero]
  have hb := in_band β.property
  have hp := free_axial_pos hb.1 R
  have hs := Critical.Cut.box_subset (show 8*s ≤ R by omega)
  refine add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun x hx => ?_))
    (add_nonneg hM (by positivity))
  have hi := Critical.Cut.box_subset (show s/4 ≤ R by omega) (hS hx)
  exact (Arrival.four_nonneg ..).trans_eq
    (whole_four hb.1.le (Λ := box R) ⟨u,hs (Finset.mem_sdiff.mp hu).1⟩
      ⟨v,hs (Finset.mem_sdiff.mp hv).1⟩ ⟨x,hi⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
