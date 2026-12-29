module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Cover.Geometry
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Rest.Cover
import Mathlib.Tactic.Abel

/-! A small-diameter positive part of a row fits in many translated
plates. Summing over all centers has bounded multiplicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet

open Finset
open StatisticalMechanics.PhaseDiagram.Pressure
open StatisticalMechanics.PhaseDiagram.Decay.Far (sub_mem_box)

variable {w : Site → ℝ} {t r : ℕ}

def dwell (w : Site → ℝ) (t : ℕ) (z : Site) : ℝ := ∑ u ∈ plate t z, w u

theorem dwell_nonneg (hw : ∀ u, 0 ≤ w u) (t : ℕ) (z : Site) : 0 ≤ dwell w t z :=
  sum_nonneg fun u _ => hw u

/-- If the positive part of the large plate has coordinate diameter at
most t, at least t² translated small plates cover that entire part. -/
theorem dwell_sq_le (hw : ∀ u, 0 ≤ w u) (htr : t ≤ r)
    (hs : ∀ u ∈ plate r 0, 0 < w u →
      ∀ v ∈ plate r 0, 0 < w v → u-v ∈ box t) :
    (t:ℝ)^2 * dwell w r 0 ^ 2 ≤ ∑ c ∈ plate (2*r) 0, dwell w t c ^ 2 := by
  classical
  by_cases hp : ∃ u ∈ plate r 0, 0 < w u
  · obtain ⟨u,hu,hpu⟩ := hp
    obtain ⟨C,hcard,hC⟩ := exists_centers t u
    have hcover : C ⊆ plate (2*r) 0 := by
      intro c hc
      have hcu : c ∈ plate t u := mem_plate.mpr
        ⟨Critical.Cut.box_subset (by omega) (hC c hc).1,(hC c hc).2⟩
      exact plate_mono (show r+t ≤ 2*r by omega) 0 (plate_trans hu hcu)
    let P := (plate r 0).filter fun v => 0 < w v
    have hP : dwell w r 0 = ∑ v ∈ P, w v := by
      symm
      refine sum_subset (filter_subset _ _) fun v hv hnv => ?_
      exact le_antisymm (le_of_not_gt fun h => hnv (mem_filter.mpr ⟨hv,h⟩)) (hw v)
    have hsmall (c : Site) (hc : c ∈ C) : dwell w r 0 ≤ dwell w t c := by
      rw [hP]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hw v
      intro v hv
      obtain ⟨hv',hvpos⟩ := mem_filter.mp hv
      have hd := sub_mem_box (hs v hv' hvpos u hu hpu) (hC c hc).1
      rw [show v-u-(c-u) = v-c by abel] at hd
      refine mem_plate.mpr ⟨Critical.Cut.box_subset (by omega) hd,?_⟩
      exact (mem_plate.mp hv').2.trans ((hC c hc).2.trans (mem_plate.mp hu).2).symm
    calc
      (t:ℝ)^2 * dwell w r 0 ^ 2 ≤ (C.card:ℝ) * dwell w r 0 ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = ∑ c ∈ C, dwell w r 0 ^ 2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ c ∈ C, dwell w t c ^ 2 :=
        sum_le_sum fun c hc => pow_le_pow_left₀ (dwell_nonneg hw r 0) (hsmall c hc) 2
      _ ≤ ∑ c ∈ plate (2*r) 0, dwell w t c ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => sq_nonneg _
  have hz : dwell w r 0 = 0 := sum_eq_zero fun u hu =>
    le_antisymm (le_of_not_gt fun h => hp ⟨u,hu,h⟩) (hw u)
  rw [hz,zero_pow (by decide : 2 ≠ 0),mul_zero]
  exact sum_nonneg fun _ _ => sq_nonneg _

/-- A fixed site is counted by at most one small plate's worth of
centers. All counted sites lie in the indicated larger plate. -/
theorem sum_dwell_le (hw : ∀ u, 0 ≤ w u) (ht : 1 ≤ t) (htr : t ≤ r) :
    (∑ c ∈ plate (2*r) 0, dwell w t c) ≤ 49*(t:ℝ)^2*dwell w (3*r) 0 := by
  classical
  let U := plate (2*r) 0
  let V := plate (3*r) 0
  have hsub (c : Site) (hc : c ∈ U) : plate t c ⊆ V :=
    fun x hx => plate_mono (show 2*r+t ≤ 3*r by omega) 0 (plate_trans hc hx)
  have hread (c : Site) (hc : c ∈ U) :
      (∑ u ∈ V, if u ∈ plate t c then w u else 0) = dwell w t c := by
    rw [← sum_filter]
    have hf : V.filter (fun u => u ∈ plate t c) = plate t c := by
      ext u
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hsub c hc h,h⟩⟩
    rw [hf]
    rfl
  calc
    (∑ c ∈ U, dwell w t c) = ∑ c ∈ U, ∑ u ∈ V, if u ∈ plate t c then w u else 0 :=
      sum_congr rfl fun c hc => (hread c hc).symm
    _ = ∑ u ∈ V, ∑ c ∈ U, if u ∈ plate t c then w u else 0 := sum_comm
    _ ≤ ∑ u ∈ V, (49*(t:ℝ)^2)*w u := by
      refine sum_le_sum fun u _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have hf : U.filter (fun c => u ∈ plate t c) ⊆ plate t u :=
        fun c hc => plate_symm (mem_filter.mp hc).2
      have hcard : ((U.filter (fun c => u ∈ plate t c)).card:ℝ) ≤ (plate t u).card :=
        Nat.cast_le.mpr (card_le_card hf)
      exact mul_le_mul_of_nonneg_right (hcard.trans (plate_size ht u).2) (hw u)
    _ = 49*(t:ℝ)^2*dwell w (3*r) 0 := by rw [dwell,mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet
end
