module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Taper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Budget

/-! Sum the charges over the first enlarged boxes touched by the
path. The multiplicity bound only counts overlapping translates and
does not depend on the number of times a site is visited. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical StatisticalMechanics.PhaseDiagram
open scoped Classical

namespace Choose

private theorem near_card (S : Finset Site) (d : ℕ) (u : Site) :
    (S.filter (fun z => u-z ∈ box d)).card ≤ (box d).card := by
  refine Finset.card_le_card_of_injOn (fun z => u-z) (fun _ hz => (Finset.mem_filter.mp hz).2)
    (fun _ _ _ _ h => sub_right_inj.mp h)

private theorem near_sum (s : ℕ) (S : Finset Site) (d : ℕ) (u : Site) :
    (∑ z ∈ S, if u-z ∈ box d then weight s u else 0) ≤ (box d).card * weight s u := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (near_card _ _ _)) (weight_nonneg _ _)

variable {I : Type} (p : I → Site) (s : ℕ) (w : List (Option I)) (L t : ℕ)

theorem overlap :
    (∑ z ∈ touch p s w (L*t),
      ∑ u ∈ touch p s w t, if u-z ∈ box (L*t+t) then weight s u else 0) ≤
    ((L+1:ℕ) : ℝ)^3 * (box t).card * cost p s w t := by
  rw [Finset.sum_comm, cost,Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => (near_sum _ _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (Linear.volume (by omega) (by rw [Nat.add_mul,one_mul]))
    (weight_nonneg _ _)

theorem spread :
    cost p s w (L*t) ≤ 16 * ((L+1:ℕ) : ℝ)^3 * cost p s w t +
      (box (2*s)).card * (16 * (↑(L*t+t : ℕ):ℝ)^4) := by
  have hc : 0 < ((box t).card:ℝ) := by rw [Pressure.box_card]; positivity
  have h := Finset.sum_le_sum (s := touch p s w (L*t)) fun _ hz => pay p s w (t := t) hz
  rw [← Finset.mul_sum, Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at h
  have he : ((touch p s w (L*t)).card:ℝ) ≤ (box (2*s)).card :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  apply le_of_mul_le_mul_left _ hc
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left (overlap p s w L t) (by norm_num))
    (mul_le_mul_of_nonneg_right he (by positivity))).trans_eq (by ring))

theorem step (hL : 1 ≤ L) (x : Option I) :
    cost p s [x] (L*t) ≤ (L:ℝ)^3 * (box t).card * (2*(s:ℝ))^4 := by
  have hc : ((touch p s [x] (L*t)).card:ℝ) ≤ (L:ℝ)^3 * (box t).card := by
    refine (Nat.cast_le.mpr ?_).trans (Linear.volume (r := t) (t := L*t) hL le_rfl)
    cases x with
    | none =>
      have he : touch p s [none] (L*t) = ∅ := by
        ext z
        simp [touch,seen,target]
      rw [he,Finset.card_empty]
      exact Nat.zero_le _
    | some i =>
      refine Finset.card_le_card_of_injOn (fun z => p i-z) ?_
        (fun _ _ _ _ h => sub_right_inj.mp h)
      intro z hz
      obtain ⟨y,hy,he⟩ := touch_mem p s [some i] hz
      have hy' : y = i := Option.some.inj (List.mem_singleton.mp hy)
      exact hy' ▸ he
  refine (Finset.sum_le_card_nsmul _ _ _ fun z _ => weight_le s z).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end Choose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
