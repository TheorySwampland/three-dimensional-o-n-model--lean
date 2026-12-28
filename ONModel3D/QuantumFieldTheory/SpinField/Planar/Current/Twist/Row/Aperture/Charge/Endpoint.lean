module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Hit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Center

/-! Separate the two small neighborhoods of the endpoints before
charging the hit estimate to all other centers. The near contribution
is paid from the total mass of the full bridge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover

open NonGaussian.Threshold (betaChi_pos)
open Scaling.Record.Contact (Annulus region window around around_card around_mem word)
open Scaling.Thermal.Length (ends)
open scoped ENNReal Classical

variable {N i j t : ℕ} {z : Site} {a : ℝ} {V : Annulus}

private theorem inside (hz : z ∈ region V j) {x : Site} (hx : x ∈ box (2^j)) :
    ‖x-z‖ ≤ (V.C+3:ℝ) * 2^j := by
  have hm := (norm_sub_le _ _).trans (add_le_add (Critical.mem_box_norm.mp hx)
    (Critical.mem_box_norm.mp hz))
  push_cast at hm
  exact hm.trans_eq (by ring)

private theorem away (ha : a * 2^j ≤ (t:ℝ)) (hz : z ∈ region V j)
    {e : Site × Site} (he : e ∈ window j)
    (hn : z ∉ around e.1 t ∪ around e.2 t) :
    e ∈ ends a (V.C+3) j z := by
  have hl (x : Site) (h : z ∉ around x t) : a * 2^j ≤ ‖x-z‖ := by
    rw [norm_sub_rev]
    exact ha.trans (le_of_not_ge (mt around_mem.mpr h))
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp he
  obtain ⟨h₁,h₂⟩ := not_or.mp (mt Finset.mem_union.mpr hn)
  exact Finset.mem_filter.mpr ⟨he,⟨hl _ h₁,inside hz hx⟩,hl _ h₂,inside hz hy⟩

theorem endpoint (V : Annulus) (N i : ℕ) (ha : a * 2^j ≤ (t:ℝ)) :
    (∑ z ∈ region V j, ∑ e ∈ window j, hit N i z e) ≤
      (∑ z ∈ region V j, ∑ e ∈ ends a (V.C+3) j z, hit N i z e) +
      ↑(2 * (box t).card) * (∑ e ∈ window j, ∑' w, word betaChi_pos.le N e w) := by
  let T (e : Site × Site) := around e.1 t ∪ around e.2 t
  let F (z : Site) (e : Site × Site) := if z ∈ T e then ∑' w, word betaChi_pos.le N e w else 0
  have h₁ (z : Site) (hz : z ∈ region V j) :
      (∑ e ∈ window j, hit N i z e) ≤
      (∑ e ∈ ends a (V.C+3) j z, hit N i z e) + ∑ e ∈ window j, F z e := by
    rw [ends,show box (2^j) ×ˢ box (2^j) = window j from rfl,Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    by_cases hn : z ∈ T e
    · exact (hit_le N i z e).trans ((ite_eq_left hn).symm.le.trans
        (le_add_of_nonneg_left zero_le))
    rw [ite_eq_left (Finset.mem_filter.mp (away ha hz he hn)).2]
    exact le_add_of_nonneg_right zero_le
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [Finset.sum_add_distrib]
  apply add_le_add le_rfl
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  unfold F
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_left
  have hs : (region V j).filter (fun z => z ∈ T e) ⊆ T e :=
    fun _ h => (Finset.mem_filter.mp h).2
  have hc : (T e).card ≤ 2 * (box t).card := by
    refine (Finset.card_union_le _ _).trans_eq ?_
    rw [around_card,around_card,two_mul]
  exact Nat.cast_le.mpr ((Finset.card_le_card hs).trans hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover
