module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Dipole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Flat

/-! The only loss in a residual two-point function comes from words
that touch the initial ball. Use the genuine hitting-time comparison
on this single bridge, with both endpoints fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open Filter NonGaussian Bridge StatisticalMechanics.PhaseDiagram Scaling.Record
open NonGaussian.Threshold (axial axial_pos betaChi_pos free_at_chi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Scaling.Record.Axis (volumeWeight)
open scoped ENNReal Classical

local notation "ν" => XY.freeState betaChi
local notation "G" N => freeGraph betaChi_pos.le (box N)

variable {N j i k q B : ℕ} {x a b : Cell N} {p A K C M ε : ℝ}

theorem response_loss (i : ℕ) (z : Site) (a b : Cell N) {f : Cell N → ℝ}
    (hf : Kept (ball z (2^i)) 1 f) :
    ENNReal.ofReal (response (G N) 1 a b) ≤
      Cover.hit N i z (a.val,b.val) + ENNReal.ofReal (response (G N) f a b) := by
  rw [Cover.hit_eq,← ordinary_total _ zero_le_one,← ordinary_total _ hf.1,← tsum_add]
  refine tsum_le_tsum fun w => ?_
  split
  · exact le_add_of_nonneg_right zero_le
  rename_i hw
  rw [zero_add]
  refine Prediction.ordinary_mono _ hf.1 hf.2.1 fun u hu => hf.2.2 u ?_
  intro h
  exact hw ⟨u,hu,Critical.mem_box_norm.mpr (by
    rw [← dist_eq_norm,Nat.cast_pow,Nat.cast_two]
    exact le_of_lt h)⟩

theorem point_hit (hB : 10 ≤ B) (hh : Contact.WeakHit ν B K N i x.val)
    (hv : Contact.around x.val (B*2^i) ⊆ box N)
    (ha : B*(2:ℝ)^i < dist a.val x.val) (hb : B*(2:ℝ)^i < dist b.val x.val) :
    ENNReal.ofReal (Contact.clock ν i) * Cover.hit N i x.val (a.val,b.val) ≤
      ENNReal.ofReal K * ∑ z ∈ Contact.around x.val (10*2^i),
        ENNReal.ofReal (Contact.insertion N (a.val,b.val) z) := by
  have hy : Contact.around x.val (10*2^i) ⊆ box N := fun z hz =>
    hv (Contact.around_mem.mpr ((Contact.around_mem.mp hz).trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hB))))
  rw [dist_eq_norm] at ha hb
  have h := Contact.endpoint hB hh hv hy (e := (a.val,b.val)) a.property b.property
    ha hb (fun _ => True)
  simpa only [and_true,ite_true,Contact.marked_total,Cover.hit] using h

theorem hit_charge (hB : 10 ≤ B) (hK : 0 < K) (hC : 0 < C)
    (hh : Contact.WeakHit ν B K N i x.val)
    (hv : Contact.around x.val (B*2^i) ⊆ box N) (h : PairBound j k C)
    (hgap : B*(2:ℝ)^i ≤ 2^(j-k))
    (ha : 2*(2:ℝ)^(j-k) ≤ dist a.val x.val) (hb : 2*(2:ℝ)^(j-k) ≤ dist b.val x.val) :
    ENNReal.ofReal (amplitude ν (2^i)) * Cover.hit N i x.val (a.val,b.val) ≤
      ENNReal.ofReal (K * 21^3 * C * amplitude ν (2^j) * axial ν (2^j)) := by
  have hp : 0 < (2:ℝ)^(j-k) := by positivity
  have hm := point_hit hB hh hv (a := a) (b := b)
    (by linarith only [ha,hgap,hp]) (by linarith only [hb,hgap,hp])
  let T := Contact.around x.val (10*2^i)
  have hf : T ⊆ box N := fun z hz =>
    hv (Contact.around_mem.mpr ((Contact.around_mem.mp hz).trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hB))))
  have hz (z : Site) (h₀ : z ∈ T) :
      Contact.insertion N (a.val,b.val) z ≤ C * amplitude ν (2^j) * axial ν (2^j) := by
    have h₁ := Contact.around_mem.mp h₀
    rw [← dist_eq_norm,Nat.cast_mul,Nat.cast_pow,Nat.cast_two,Nat.cast_ofNat] at h₁
    have h₂ : 10*(2:ℝ)^i ≤ B*(2:ℝ)^i :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by positivity)
    exact h.insertion ⟨z,hf h₀⟩ a b
      (by change _ ≤ dist a.val z; linarith only [ha,hgap,h₁,h₂,dist_triangle a.val z x.val])
      (by change _ ≤ dist b.val z; linarith only [hb,hgap,h₁,h₂,dist_triangle b.val z x.val])
  have ht : (T.card:ℝ) ≤ 21^3 * ((2:ℝ)^i)^3 := by
    unfold T
    rw [Contact.around_card]
    have h₁ := Contact.cube_upper 10 (t := 2^i) (one_le_pow₀ one_le_two)
    norm_num at h₁ ⊢
    exact h₁
  have hg := axial_pos free_at_chi (2^j)
  have hj := amplitude_pos free_at_chi (2^j)
  have hr := show 0 < ((2:ℝ)^i)^3 by positivity
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc,← ENNReal.ofReal_mul hr.le,← Contact.clock,
    ← ENNReal.ofReal_mul hr.le]
  refine hm.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Contact.insertion_nonneg ..),
    ← ENNReal.ofReal_mul hK.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum := Finset.sum_le_card_nsmul T _ _ hz
  rw [nsmul_eq_mul] at hsum
  exact (mul_le_mul_of_nonneg_left (hsum.trans
    (mul_le_mul_of_nonneg_right ht (by positivity))) hK.le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
