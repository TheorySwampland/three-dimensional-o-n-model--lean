module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Dimension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Group

/-! At each of the four small spins the ten bounded energy intervals
and the remaining half-line cover the full allowed range. No endpoint
or asymptotic approximation is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate

open Finset

variable {C : Table} {h l lo : ℕ} {A : Form} {E Δ x y : ℝ}

theorem segment_value (C : Table) (h l n : ℕ) (hc : Coordinates A E x y) :
    (∑ m ∈ range 12, value (segmentCoeff C h l A m n) * mon 11 m x y) =
    20^11 * slice C h n E l := by
  simp only [segmentCoeff, splitSum_value, fixedCoeff, total_value, Int.cast_mul,
    Int.ofNat_eq_natCast, Int.cast_natCast, sum_mul]
  rw [sum_comm, slice, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have ha' : a ≤ 11 := by have := mem_range.mp ha; omega
  calc
    _ = (dimCoeff C h a b n : ℝ) * (if a % 2 = 0 then 1 else Real.sqrt 2) * (l : ℝ)^b *
        (∑ m ∈ range 12, (↑(20^(11-a) * weight A a 11 m) : ℝ) * mon 11 m x y) := by
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      push_cast
      ring
    _ = _ := by rw [hc.expand ha']; ring

theorem segment_pos (hs : checkSegment C h l A = true) (hc : Coordinates A E x y)
    (hh : 10 < h) (h₁ : 1 / 2 ≤ Δ) (h₂ : Δ ≤ h / 20) :
    0 < polynomial C Δ E l := by
  obtain ⟨u,v,hd⟩ := dimension_coordinates hh h₁ h₂
  apply pos_of_mul_pos_right _ (show 0 ≤ (20:ℝ)^11 by norm_num)
  rw [← slice_value C E l hd]
  refine hd.sum_pos fun n hn => ?_
  apply pos_of_mul_pos_right _ (show 0 ≤ (20:ℝ)^11 by norm_num)
  rw [← segment_value C h l n hc]
  exact hc.sum_pos fun m hm => value_pos (each_iff.mp (each_iff.mp hs n hn) m hm)

theorem cover (lo : ℕ) (hE : (lo : ℝ) ≤ 20*E) :
    ∃ j < 11, ∃ x y, Coordinates (segment lo j) E x y := by
  by_cases htop : (↑(lo + offset 10) : ℝ) ≤ 20*E
  · refine ⟨10, by decide, 1, 20*E - ↑(lo + offset 10), ?_⟩
    rw [segment, ite_eq_right (by decide : ¬10 < (10:ℕ))]
    refine ⟨zero_le_one, sub_nonneg.mpr htop, ?_, ?_⟩
    · simp
    · simp
  suffices H : ∀ k ≤ 10, 20*E < (↑(lo + offset k) : ℝ) →
      ∃ j < k, ∃ x y, Coordinates (segment lo j) E x y by
    obtain ⟨j,hj,hs⟩ := H 10 le_rfl (lt_of_not_ge htop)
    exact ⟨j,by omega,hs⟩
  intro k
  induction k with
  | zero =>
    intro _ h
    rw [show offset 0 = 0 by rfl, Nat.add_zero] at h
    exact (h.not_ge hE).elim
  | succ k ih =>
    intro hk ht
    rcases lt_or_ge (20*E) (↑(lo + offset k) : ℝ) with hlt | hle
    · obtain ⟨j,hj,hs⟩ := ih (by omega) hlt
      exact ⟨j,by omega,hs⟩
    · refine ⟨k, Nat.lt_succ_self _, ?_⟩
      rw [segment, ite_eq_left (by omega : k < 10)]
      exact coordinates (by exact_mod_cast hle.trans_lt ht) hle ht.le

theorem fixed_pos (hs : checkFixed C h l lo = true) (hE : (lo : ℝ) ≤ 20*E)
    (hh : 10 < h) (h₁ : 1 / 2 ≤ Δ) (h₂ : Δ ≤ h / 20) :
    0 < polynomial C Δ E l := by
  obtain ⟨j,hj,x,y,hxy⟩ := cover lo hE
  exact segment_pos (each_iff.mp hs j hj) hxy hh h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate
