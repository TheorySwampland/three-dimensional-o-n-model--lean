module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Permutation

/-! Apply exchangeability and similarity covariance directly to the ordered kernel, including the collision convention. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical.Interaction (Kernel)
open Critical (Spacing)
open Mark
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment (Exchangeable)
open Letter.Period.Magnetic.Short (locations units)
open Letter.Period.Magnetic.Short.Free (pins encode_monic)
open scoped Classical

variable {K : Kernel 2} {δ : ℝ} {w : Family}

open Letter.Period.Magnetic.Short.Free (placed placed_center)
open Matrix

namespace Raw

theorem symmetric (hx : Exchangeable K) : Mobius.Table.Symmetric K :=
  fun n c x _ σ => hx n σ c x

theorem law_entry (hx : Exchangeable K) (w : Family) :
    moment (law K δ) w = if Function.Injective (locations w)
      then units (fun x => x^δ) w * K w.1 (fun i => (w.2 i).pin.2.2) (locations w) else 0 := by
  rw [law_moment]
  split
  · rename_i h
    rw [encode_monic,map_smul,smul_eq_mul,Mobius.Table.value_monic (symmetric hx) _ h]
  rfl

theorem law_word (hx : Exchangeable K) (hw : Mark.Interior w) :
    moment (law K δ) w = (∏ i, (w.2 i).first^δ) *
      K w.1 (fun i => (w.2 i).color) (fun i => (w.2 i).center) := by
  have h : Function.Injective (locations w) := hw.2
  have he (x : Item) : x.pin.2.2 = x.color := by cases x <;> rfl
  rw [law_entry hx,ite_eq_left h]
  simp only [he]
  rfl

theorem units_placed (q : Sphere) (v : Family) :
    units (fun x => x^δ) (placed q v) = (q.2.val ^ δ)^v.1 * units (fun x => x^δ) v := by
  have he (i) : ((placed q v).2 i).first^δ = q.2.val^δ * (v.2 i).first^δ := by
    change (q.2.val * (v.2 i).pin.2.1.val)^δ = _
    rw [Real.mul_rpow q.2.property.le (v.2 i).pin.2.1.property.le]
    cases v.2 i <;> rfl
  rw [units]
  simp only [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

theorem law_similar (hx : Exchangeable K) (hc : Critical.Interaction.Conformal K δ) :
    Similar (law K δ) := by
  refine Similar.of_single fun q m => ?_
  let v := Source.list id m
  have he : word ℝ v = AddMonoidAlgebra.single m 1 := by
    rw [Source.list_word,Speed.Depth.Radial.Magnetic.Word.Cut.Free.product,Multiset.map_id]
  rw [← affine_single,← he]
  have hp : affine ℝ q (word ℝ v) = word ℝ (placed q v) := by
    rw [affine_product]
    rfl
  have hi : Function.Injective (locations (placed q v)) ↔ Function.Injective (locations v) := by
    have eq (i j) : locations (placed q v) i = locations (placed q v) j ↔
        locations v i = locations v j := by
      rw [placed_center,placed_center,add_right_inj]
      exact (smul_right_injective _ q.2.property.ne').eq_iff
    exact ⟨fun h _ _ e => h ((eq _ _).mpr e),fun h _ _ e => h ((eq _ _).mp e)⟩
  rw [hp]
  change moment (law K δ) (placed q v) = moment (law K δ) v
  simp only [law_entry hx,hi]
  split
  · rename_i hv
    have he := (hc v.1 (fun i => (v.2 i).pin.2.2) (locations v) hv).1 1 q.1 q.2.val
      (by simp) q.2.property
    have hz : locations (placed q v) = (fun i => q.2.val • locations v i + q.1) := by
      funext i
      rw [placed_center,add_comm]
    rw [units_placed,hz]
    simp only [one_mulVec,neg_mul,mul_comm (v.1:ℝ),Real.rpow_neg q.2.property.le,
      Real.rpow_mul_natCast q.2.property.le] at he
    change _ * K v.1 (fun i => (v.2 i).pin.2.2) _ = _
    rw [he,mul_comm ((q.2.val ^ δ)^v.1),mul_assoc,← mul_assoc ((q.2.val ^ δ)^v.1),
      mul_inv_cancel₀ (pow_ne_zero v.1 (Real.rpow_pos_of_pos q.2.property δ).ne'),one_mul]
  rfl

end Raw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
