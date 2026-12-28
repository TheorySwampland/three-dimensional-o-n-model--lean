module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Replay

/-! Expand the two endpoint labels of a prefix-restricted reading.
The same endpoint sum is used for both the hit and mark laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian Threshold Thermal.Length
open IntegerCharge.Growth.History (State)
open scoped ENNReal Classical

variable {ν : State} {V : Annulus} {N i j : ℕ} {z : Site} {R : ℝ}

theorem hit_row (ν : State) (V : Annulus) (N i j : ℕ) (z : Site) (R : ℝ) (P : Set Site → Prop) :
    (ordinary ν N j).raw (fun u => visit V.a V.A j (2^i) z u = 1 ∧ P (outer z R u)) =
      ENNReal.ofReal (unit ν j) * ∑ e ∈ ends V.a V.A j z, ∑' w : List ↥(box N),
        if (∃ a ∈ w, a.val - z ∈ box (2^i)) ∧ P (outer z R (e,w))
        then word betaChi_pos.le N e w else 0 := by
  rw [Table.raw,tsum_prod',tsum_eq_sum (s := ends V.a V.A j z)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hm : e ∈ window j := (Finset.mem_filter.mp he).1
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    by_cases hh : ∃ a ∈ w, a.val - z ∈ box (2^i) <;>
      simp only [visit,he,true_and,hh,ite_true,ite_false,ordinary,weight,hm] <;> simp [mul_ite]
  intro e he
  simp [visit,he]

theorem mark_row (ν : State) (V : Annulus) (N j : ℕ) (x z : Site) (R : ℝ) (P : Set Site → Prop) :
    (marked ν N j x).raw (fun u => Admitted V j z u ∧ P (outer z R u)) =
      ENNReal.ofReal (unit ν j) * ∑ e ∈ ends V.a V.A j z, ∑' w : List ↥(box N),
        if P (outer z R (e,w)) then markedWord N e x w else 0 := by
  rw [Table.raw,tsum_prod',tsum_eq_sum (s := ends V.a V.A j z)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hm : e ∈ window j := (Finset.mem_filter.mp he).1
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    simp [Admitted,he,marked,hm,mul_ite]
  intro e he
  simp [Admitted,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
