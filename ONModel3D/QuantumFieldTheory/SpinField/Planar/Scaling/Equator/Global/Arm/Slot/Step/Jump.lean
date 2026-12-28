module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Descent
import Mathlib.Tactic.Linarith

/-! # Both tip estimates need only a single horizontal step

The cap decomposition works from the wider end toward the
tangency. It bounds the price at every sufficiently small width
and every positive radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

theorem outside (d : Side) (p : Pole) (hr : 0 < r) (hu : l ≤ 1/64) :
    wall d p r l 0 ⊆ outer r := by
  rintro z ⟨hz,h⟩
  obtain ⟨hx,hx',hy,hy'⟩ := zone_range hr (by linarith only [hu]) hz
  have he : |z.im| = rise p z := by rw [← rise_abs p,abs_of_pos hy]
  have ha : |z.re| < 2*r := by
    rw [← along_abs d,abs_of_pos hx]
    linarith only [hx',mul_le_mul_of_nonneg_right hu hr.le,hr]
  have hv : 0 ≤ rise p z - r := by simpa using h
  exact ⟨⟨he.trans_lt hy',abs_lt.mp ha⟩,
    fun h₁ => by linarith only [hv,he,h₁.1]⟩

theorem inside (d : Side) (p : Pole) (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1/64) :
    area d p r l \ (wall d p r l 0 ∪ cap d p r l) ⊆ base d r l := by
  rintro z ⟨hz,hn⟩
  obtain ⟨hx,hx',hy,_⟩ := zone_range hr (by linarith only [hu]) hz
  have he : |z.im| = rise p z := by rw [← rise_abs p,abs_of_pos hy]
  have hm : |z.im| < r := by
    by_contra! h
    have h' : 0 ≤ rise p z - r := by linarith only [h,he]
    exact hn (Or.inl ⟨hz,by simpa using h'⟩)
  rcases lt_or_ge (along d z) (chord r z.im) with hc|hc
  · exact base_disk hx hm hc
  rcases lt_or_ge (along d z) (l*r) with h|h
  · exact (hn (Or.inr ⟨mem_tip.mpr ⟨hm,hc,h⟩,hy⟩)).elim
  exact base_wing hr hl hx' hm h

theorem initial_le (hs : Submodular S) (d : Side) (p : Pole)
    (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1/64) :
    price S (cap d p r l) (base d r l) (outer r) ≤ fee S d p r l 0 :=
  add_le_add
    (forward hs (window_cap ..)
      ((window_area ..).sdiff ((window_wall ..).union (window_cap ..))) (window_base ..)
      (inside d p hr hl hu) ((apart d hr hl).mono_left inter_subset_left))
    (forward hs (window_cap ..) (window_wall ..) (window_outer _)
      (outside d p hr hu) (apart_outer fun _ h => (mem_tip.mp h.1).1))

theorem cover_tip (d : Side) (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1/64) :
    tip d r l = cap d .north r l ∪ cap d .south r l := by
  refine Subset.antisymm ?_ (union_subset inter_subset_left inter_subset_left)
  intro z hz
  have h : l^2*r ≤ r :=
    mul_le_of_le_one_left hr.le (by nlinarith only [hl,hu])
  have ht : 0 < |z.im| := by linarith only [depth hr hz,h]
  rcases ne_iff_lt_or_gt.mp (abs_pos.mp ht) with h'|h'
  · exact Or.inr ⟨hz,neg_pos.mpr h'⟩
  exact Or.inl ⟨hz,h'⟩

theorem Bound.cost_le (h : Bound S C D) (hs : Submodular S) (he : ExteriorMonotone S)
    (hb : SiteBound S b) (hC : 0 < C) (hD : 0 < D) (d : Side) (hr : 0 < r)
    (hl : 0 < l) (hu : l ≤ 1/64) : cost S d r l ≤ 2*(12*C + 36*b*D^2)*l := by
  have ht (p : Pole) := (initial_le hs d p hr hl hu).trans
    (h.fee_le hs he hb hC hD d p hr hl hu ⟨le_rfl,by positivity⟩)
  rw [cost,cover_tip d hr hl hu]
  refine (union_le hs (window_cap ..) (window_cap ..) (window_base ..) (window_outer _)
    ?_ ?_ ?_).trans ?_
  · exact disjoint_left.mpr fun _ h₁ h₂ =>
      not_lt_of_ge (le_of_lt (show (0:ℝ) < _ from h₁.2)) (neg_pos.mp h₂.2)
  · rw [← cover_tip d hr hl hu]
    exact apart d hr hl
  · rw [← cover_tip d hr hl hu]
    exact apart_outer fun _ hx => (mem_tip.mp hx).1
  linarith only [ht .north,ht .south]

theorem Bound.tips (h : Bound S C D) (hs : Submodular S) (he : ExteriorMonotone S)
    (hb : SiteBound S b) (hC : 0 < C) (hD : 0 < D) : Buffer.Tips S := by
  have hb' : 0 ≤ b := (abs_nonneg _).trans (hb 0 ∅)
  let K := 4*(12*C + 36*b*D^2)
  have hK : 0 < K := by unfold K; positivity
  intro δ hδ
  let l := min δ (min (1/64) (δ/K))
  have hl : 0 < l := by unfold l; positivity
  have hu : l ≤ 1/64 := (min_le_right ..).trans (min_le_left ..)
  have hk : K*l ≤ δ := (le_div_iff₀' hK).mp ((min_le_right ..).trans (min_le_right ..))
  refine ⟨l,hl,min_le_left ..,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  change cost S .west r l + cost S .east r l ≤ δ
  unfold K at hk
  linarith only [h.cost_le hs he hb hC hD .west hr hl hu,h.cost_le hs he hb hC hD .east hr hl hu,hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump
end
