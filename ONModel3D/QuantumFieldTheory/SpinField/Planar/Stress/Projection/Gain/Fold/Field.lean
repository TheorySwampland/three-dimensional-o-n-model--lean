module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Window

/-!
# Domination of a signed window by a uniform translated window

A vertex of the near half-box has at most two preimages under the
site reflection. This is the only multiplicity loss per magnetic leg.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


variable {a b : ℝ} {x y : Site}

theorem compare_leg (i : Fin 2) (hx : 0 ≤ x 0)
    (hy : y = top i x ∨ y = M (top i x)) (ha : |a| ≤ b) :
    Compare (b • leg i (top i x)) (a • leg i y) := by
  have he : symm (leg i y) = symm (leg i (top i x)) := by
    rcases hy with rfl | rfl <;> simp only [symm_leg, plus_M]
  constructor
  · simp only [symm, flip_smul, ← smul_add]
    change Dominates (b • symm _) (a • symm _)
    rw [he, symm_leg]
    exact Dominates.weighted (Positive.plus _ _) ha
  · simp only [skew, flip_smul, ← smul_sub]
    change Dominates (b • skew _) (a • skew _)
    rcases hy with rfl | rfl
    · rw [skew_leg]
      exact Dominates.weighted (Positive.minus i x hx) ha
    · rw [← flip_leg, skew_flip, skew_leg, smul_neg]
      exact (Dominates.weighted (Positive.minus i x hx) ha).neg

theorem compare_leg_same (i : Fin 2) (hx : 0 ≤ x 0) (ha : |a| ≤ b) :
    Compare (b • leg i (top i x)) (a • leg i x) :=
  compare_leg i hx (by unfold top; split <;> simp) ha

theorem compare_leg_other (i : Fin 2) (hx : 0 ≤ x 0) (ha : |a| ≤ b) :
    Compare (b • leg i (top i x)) (a • leg i (M x)) :=
  compare_leg i hx (by unfold top; split <;> simp) ha

def right (r : ℕ) (w : Site → ℝ) (x : Site) := if x ∈ box r then w x else 0

def left (r : ℕ) (w : Site → ℝ) (x : Site) :=
  if x ∈ box r ∧ 0 < x 0 then w (M x) else 0

theorem sum_right (r : ℕ) (w : Site → ℝ) (i : Fin 2) :
    (∑ x ∈ support r r, right r w x • leg i x) =
      ∑ x ∈ (box r).filter (fun x => 0 ≤ x 0), w x • leg i x := by
  have hs : (box r).filter (fun x => 0 ≤ x 0) ⊆ support r r :=
    fun _ h => mem_support (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2
  rw [← Finset.sum_subset hs (f := fun x => right r w x • leg i x) (by
    intro x hx hg
    have : x ∉ box r := fun h => hg (Finset.mem_filter.mpr ⟨h, support_nonneg le_rfl hx⟩)
    rw [right, ite_eq_right this, zero_smul])]
  exact Finset.sum_congr rfl fun _ hx => by rw [right, ite_eq_left (Finset.mem_filter.mp hx).1]

theorem sum_left (r : ℕ) (w : Site → ℝ) (i : Fin 2) :
    (∑ x ∈ support r r, left r w x • leg i (M x)) =
      ∑ x ∈ (box r).filter (fun x => ¬ 0 ≤ x 0), w x • leg i x := by
  have hs : (box r).filter (fun x => 0 < x 0) ⊆ support r r :=
    fun _ h => mem_support (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2.le
  rw [← Finset.sum_subset hs (f := fun x => left r w x • leg i (M x)) (by
    intro x _ hg
    rw [left, ite_eq_right (mt Finset.mem_filter.mpr hg), zero_smul])]
  refine Finset.sum_bij (fun x _ => M x) ?_ (fun _ _ _ _ h => M_injective h) ?_ ?_
  · intro x hx
    obtain ⟨h, g⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨M_mem.mpr h, by rw [M_zero]; omega⟩
  · intro x hx
    obtain ⟨h, g⟩ := Finset.mem_filter.mp hx
    exact ⟨M x, Finset.mem_filter.mpr ⟨M_mem.mpr h, by rw [M_zero]; omega⟩, M_M x⟩
  · intro x hx
    rw [left, ite_eq_left (Finset.mem_filter.mp hx)]

theorem Compare.combine {V U : Observable} (h : Compare X Y) (g : Compare V U) :
    Compare (X+V) (Y+U) := by
  constructor
  · simp only [symm, flip_add, add_add_add_comm X V, add_add_add_comm Y U]
    exact h.even.combine g.even
  · simp only [skew, flip_add, add_sub_add_comm]
    exact h.odd.combine g.odd

theorem compare_field (ν : ProbabilityMeasure (SpinConfiguration 2)) (n r : ℕ) (i : Fin 2)
    {w : Site → ℝ} (hw : ∀ x ∈ box r, |w x| ≤ (n:ℝ)/scale ν r) :
    Compare ((2*(n:ℝ)) • side ν r r i) (Signal.field (box r) w i) := by
  let b := (n:ℝ)/scale ν r
  have hb := div_nonneg (Nat.cast_nonneg n) (scale_nonneg ν r)
  have hr (x : Site) : |right r w x| ≤ b := by
    unfold right
    split
    · exact hw _ (by assumption)
    · rw [abs_zero]; exact hb
  have hl (x : Site) : |left r w x| ≤ b := by
    unfold left
    split
    · exact hw _ (M_mem.mpr (by tauto))
    · rw [abs_zero]; exact hb
  have ht : ((n:ℝ) • side ν r r i) = ∑ x ∈ support r r, b • leg i (top i x) := by
    rw [side_eq, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [smul_smul]; rfl
  rw [mul_smul, two_smul, ht]
  have hr' := Compare.sum (s := support r r) fun x hx =>
    compare_leg_same i (support_nonneg le_rfl hx) (hr x)
  have hl' := Compare.sum (s := support r r) fun x hx =>
    compare_leg_other i (support_nonneg le_rfl hx) (hl x)
  rw [sum_right] at hr'
  rw [sum_left] at hl'
  have h := hr'.combine hl'
  rw [Finset.sum_filter_add_sum_filter_not] at h
  have he : (∑ x ∈ box r, w x • leg i x) = Signal.field (box r) w i := by
    funext ω
    rw [Finset.sum_apply]
    rfl
  rw [he] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
