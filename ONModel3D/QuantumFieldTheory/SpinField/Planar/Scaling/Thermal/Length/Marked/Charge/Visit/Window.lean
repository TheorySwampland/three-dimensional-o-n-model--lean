module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Visit.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Drop.Order
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Cancel
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Free
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Susceptibility

/-! Sum the directed kernel over the first mark. Only the inner
susceptibility is needed. The weighted two-visit estimate then
cancels one of the two terminal sums on the whole free lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Visit

open NonGaussian Bridge Qualification
open NearLeg (factor factor_pos)
open Critical (slidingConstant slidingConstant_pos)
open Collision (State)
open Collision.Fusion (A)
open Return (Active)

variable {ν : State} {E : Finset Site} {r R L : ℕ} {δ t b C p : ℝ} {x v : Site}

def columnCost (L : ℕ) : ℝ := slidingConstant * (2*(L:ℝ)+1)^2 + (2*(L:ℝ)+1)^3 * factor

theorem columnCost_pos (L : ℕ) : 0 < columnCost L := by
  have hs := slidingConstant_pos
  have hf := factor_pos
  unfold columnCost
  positivity

private theorem local_sum (hν : Active ν) (hr : 0 < r)
    (h : Sector r L E) (w : Site) (hw : w ∈ E) :
    (∑ z ∈ E, twoPoint ν (w-z)) ≤ slidingConstant * (2*(L:ℝ)+1)^2 * (r:ℝ)^3 * A ν r := by
  have hh : (∑ z ∈ E, twoPoint ν (w-z)) ≤ boxSum ν ((2*L+1)*r) := by
    have he (z : Site) : twoPoint ν (w-z) = twoPoint ν (z-w) := by
      rw [← hν.twoPoint_neg (w-z),neg_sub]
    simp_rw [he]
    apply Critical.sum_spinTwoPoint_le hν.twoPoint_nonneg
    intro z hz
    rw [Critical.mem_box_norm]
    have h₁ := Critical.mem_box_norm.mp (h.1 hw)
    have h₂ := Critical.mem_box_norm.mp (h.1 hz)
    push_cast at h₁ h₂ ⊢
    exact (norm_sub_le _ _).trans (by linarith only [h₁,h₂,Nat.cast_nonneg (α:=ℝ) r])
  refine (hh.trans (Ratio.Window.box_multiple hν hr (by omega : 0 < 2*L+1))).trans_eq ?_
  rw [A]
  push_cast
  field_simp

theorem Sector.column (h : Sector r L E) (hν : Active ν) (hr : 0 < r)
    (hx : x ≤ 0) (w : Site) (hw : w ∈ E) :
    (∑ z ∈ E, background ν x z w) ≤ columnCost L * (r:ℝ)^3 * A ν r := by
  have hg := hν.twoPoint_pos x
  have ha := hν.A_pos hr
  have hf := factor_pos
  have hh (z : Site) (hz : z ∈ E) :
      background ν x z w ≤ twoPoint ν (w-z) + factor * A ν r := by
    have hb : background ν x z w ≤ twoPoint ν (w-z) +
        twoPoint ν w * twoPoint ν (x-z) / twoPoint ν x := by
      obtain ⟨β,hβ,rfl⟩ := hν
      exact background_upper hβ.1 _ _ _
    refine hb.trans (add_le_add le_rfl ?_)
    rw [div_le_iff₀ hg]
    have hl : twoPoint ν (x-z) ≤ twoPoint ν x := by
      rw [← hν.twoPoint_neg (x-z),← hν.twoPoint_neg x]
      exact Drop.orthant hν.magnetic_order (neg_nonneg.mpr hx)
        (neg_le_neg (sub_le_self _ (h.2 z hz).1))
    exact mul_le_mul (h.leg hν hr hw) hl (hν.twoPoint_nonneg _) (by positivity)
  refine (Finset.sum_le_sum hh).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  refine (add_le_add (local_sum hν hr h w hw)
    (mul_le_mul_of_nonneg_right (h.card_le hr) (by positivity))).trans_eq ?_
  unfold columnCost
  ring

theorem Selected.cancel (h : Selected ν x r L δ) (hν : Active ν) (hr : 0 < r)
    (hx : x ≤ 0) (hd : 0 < δ) (ht : 0 < t)
    (hl : ∀ z ∈ box (L*r), 0 ≤ z → (r:ℤ) ≤ z 0 →
      t ≤ background ν x z v) :
    δ^2 * t * amplitude ν r ≤ 4 * columnCost L * A ν r * background ν x 0 v := by
  obtain ⟨E,hE,hc,he⟩ := h
  have hw : Window.Weighted (background ν x) 0 v := by
    obtain ⟨β,hβ,rfl⟩ := hν
    exact Window.free_weighted hβ.1 _ _ _
  have hn (u y) : 0 ≤ background ν x u y := by
    obtain ⟨β,hβ,rfl⟩ := hν
    exact background_nonneg hβ.1 _ _ _
  have hb := hν.amplitude_pos r
  have ha := hν.A_pos hr
  have hf := columnCost_pos L
  have hh := hw.cancel hn E (mul_pos hd hb) (M := columnCost L * (r:ℝ)^3 * A ν r)
    (by positivity) he (hE.column hν hr hx)
  have hm : δ * (r:ℝ)^3 * t ≤ ∑ z ∈ E, background ν x z v := by
    refine (mul_le_mul_of_nonneg_right hc ht.le).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum E _ _ fun z hz => hl z (hE.1 hz) (hE.2 z hz).1 (hE.2 z hz).2
  apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ)^3 by positivity)
  convert (mul_le_mul_of_nonneg_left hm (mul_pos hd hb).le).trans hh using 1 <;> ring

theorem Selected.estimate (h : Selected ν x r L δ) (hν : Active ν)
    (hx : x ≤ 0) (hr : 0 < r) (hR : 0 < R) (hd : 0 < δ) (hb : 0 < b)
    (hl : ∀ z ∈ box (L*r), 0 ≤ z → (r:ℤ) ≤ z 0 →
      b * ((r:ℝ)/R) * A ν R ≤ background ν x z v)
    (hu : background ν x 0 v ≤ C * p) :
    ((r:ℝ)/R) * A ν R * amplitude ν r ≤
      (4 * columnCost L * C / (δ^2 * b)) * A ν r * p := by
  have ha := hν.A_pos hR
  have ha' := hν.A_pos hr
  have hc := columnCost_pos L
  have hh := (h.cancel hν hr hx hd (t := b * ((r:ℝ)/R) * A ν R) (by positivity) hl).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < δ^2 * b by positivity)
  convert hh using 1 <;> field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Visit
end
