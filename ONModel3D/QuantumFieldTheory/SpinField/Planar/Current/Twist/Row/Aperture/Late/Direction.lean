module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Price

/-! Read the same separated endpoint window in both directions. Reversal
doubles the one-sided estimate regardless of repeated visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open Chosen (graph ends mark Law)
open scoped ENNReal Classical

open Contact (marked Return markedWord Nearby Table region window)
variable {r H : ℝ}

def oneWay (V : Annulus) (N j : ℕ) (r H : ℝ) :=
  ∑ e ∈ window j, ∑ x ∈ allowed V j e, selected N r H e x

theorem near_swap (V : Annulus) (j : ℕ) (x : Site) (e : Site × Site)
    (h : e ∈ near V j x) : e.swap ∈ near V j x := by
  obtain ⟨he,h₁,h₂⟩ := Finset.mem_filter.mp h
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp he
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,ha⟩,h₂,h₁⟩

theorem sum_swap (V : Annulus) (j : ℕ) (x : Site) (f : Site × Site → ℝ≥0∞) :
    (∑ e ∈ near V j x, f e.swap) = ∑ e ∈ near V j x, f e :=
  Finset.sum_bij (fun e _ => e.swap) (fun e he => near_swap V j x e he)
    (fun _ _ _ _ h => Prod.swap_injective h)
    (fun e he => ⟨e.swap,near_swap V j x e he,rfl⟩) (fun _ _ => rfl)

theorem raw_return (ν : Law) (V : Annulus) (N j : ℕ) (x : Site) (r H : ℝ) :
    ENNReal.ofReal ((marked ν N j x).read (fun u => Nearby V j x u ∧ Return x r H u)) =
      ENNReal.ofReal (Contact.unit ν j) * ∑ e ∈ near V j x, ∑' w,
        if Return x r H (e,w) then markedWord N e x w else 0 := by
  rw [Table.read,ENNReal.ofReal_toReal (Table.raw_finite _ _),Table.raw,tsum_prod',
    tsum_eq_sum (s := near V j x),Finset.mul_sum]
  · refine Finset.sum_congr rfl fun e he => ?_
    have hm : e ∈ window j := (Finset.mem_filter.mp he).1
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    simp only [Nearby,marked,ite_eq_left hm,show e ∈ Scaling.Thermal.Length.ends (V.a/2)
      (V.A+V.a/2) j x from he,true_and,mul_ite,mul_zero]
  intro e he
  unfold near at he
  simp [Nearby,he]

theorem returned (ν : Law) (V : Annulus) (N j : ℕ) (hr : 0 ≤ r) (hH : r < H) :
    ENNReal.ofReal (Contact.returns ν V N j r H) ≤
      2 * (ENNReal.ofReal (Contact.unit ν j) * oneWay V N j r H) := by
  have he : oneWay V N j r H =
      ∑ x ∈ region V j, ∑ e ∈ near V j x, selected N r H e x := by
    simp only [oneWay,allowed,Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter]
    have hs : near V j x ⊆ window j := Finset.filter_subset ..
    rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hs]
  rw [Contact.returns,ENNReal.ofReal_sum_of_nonneg (fun _ _ => Table.read_nonneg ..),
    he,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [raw_return,mul_left_comm]
  refine mul_le_mul_right ((Finset.sum_le_sum fun e _ => reverse hr hH N e x).trans_eq ?_) _
  rw [Finset.sum_add_distrib,sum_swap V j x (fun e => selected N r H e x),two_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late
