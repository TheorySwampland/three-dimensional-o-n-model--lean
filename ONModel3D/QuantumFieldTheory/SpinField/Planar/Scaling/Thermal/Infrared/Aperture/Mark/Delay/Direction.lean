module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Direction

/-! Read the restricted endpoint window in either direction. The
normalizing constant belongs to the same row as the marked path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (Annulus)
open scoped ENNReal Classical

variable (τ : Length.Band)
local notation "ν" => XY.freeState τ


open Contact (Return Table region window)
open Current.Twist.Row.Aperture.Late (allowed sum_swap)
open Current.Twist.Row.Aperture.Late renaming near → admissibleEnds
variable {r H : ℝ}

def oneWay (V : Annulus) (N j : ℕ) (r H : ℝ) :=
  ∑ e ∈ window j, ∑ x ∈ allowed V j e, selected τ N r H e x

theorem raw_return (V : Annulus) (N j : ℕ) (x : Site) (r H : ℝ) :
    ENNReal.ofReal ((marked τ N j x).read (fun u => Contact.Nearby V j x u ∧ Return x r H u)) =
      ENNReal.ofReal (Contact.unit ν j) * ∑ e ∈ admissibleEnds V j x, ∑' w,
        if Return x r H (e,w) then markedWord τ N e x w else 0 := by
  rw [Table.read,ENNReal.ofReal_toReal (Table.raw_finite _ _),Table.raw,tsum_prod',
    tsum_eq_sum (s := admissibleEnds V j x),Finset.mul_sum]
  · refine Finset.sum_congr rfl fun e he => ?_
    have hm : e ∈ window j := (Finset.mem_filter.mp he).1
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    simp only [Contact.Nearby,marked,ite_eq_left hm,show e ∈ Scaling.Thermal.Length.ends (V.a/2)
      (V.A+V.a/2) j x from he,true_and,mul_ite,mul_zero]
  intro e he
  unfold admissibleEnds at he
  simp [Contact.Nearby,he]

theorem returned (V : Annulus) (N j : ℕ) (hr : 0 ≤ r) (hH : r < H) :
    ENNReal.ofReal (returns τ V N j r H) ≤
      2 * (ENNReal.ofReal (Contact.unit ν j) * oneWay τ V N j r H) := by
  have he : oneWay τ V N j r H =
      ∑ x ∈ region V j, ∑ e ∈ admissibleEnds V j x, selected τ N r H e x := by
    simp only [oneWay,allowed,Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter]
    have hs : admissibleEnds V j x ⊆ window j := Finset.filter_subset ..
    rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hs]
  rw [returns,ENNReal.ofReal_sum_of_nonneg (fun _ _ => Table.read_nonneg ..),
    he,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [raw_return,mul_left_comm]
  refine mul_le_mul_right ((Finset.sum_le_sum fun e _ => reverse τ hr hH N e x).trans_eq ?_) _
  rw [Finset.sum_add_distrib,sum_swap V j x (fun e => selected τ N r H e x),two_mul]
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay
end
