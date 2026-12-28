module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Cover

/-! A compactly supported fourth-power taper. The unscaled weight
makes the boundary error an explicit fourth power of the enlargement
radius. All translates are counted, including the ones at corners. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical
open scoped Classical

namespace Choose

def weight (s : ℕ) (z : Site) := max (2*(s:ℝ) - ‖z‖) 0 ^ 4

theorem weight_nonneg (s : ℕ) (z : Site) : 0 ≤ weight s z := by
  unfold weight
  positivity

theorem weight_le (s : ℕ) (z : Site) : weight s z ≤ (2*(s:ℝ))^4 := by
  apply pow_le_pow_left₀ (le_max_right _ _)
  exact max_le (sub_le_self _ (norm_nonneg _)) (by positivity)

theorem weight_mem {s : ℕ} {z : Site} (h : weight s z ≠ 0) : z ∈ box (2*s) := by
  rw [mem_box_norm,Nat.cast_mul,Nat.cast_two]
  by_contra! hn
  exact h (by rw [weight,max_eq_right (sub_nonpos.mpr hn.le)]; norm_num)

theorem weight_move {s d : ℕ} {z u : Site} (h : u-z ∈ box d) :
    weight s z ≤ 16 * weight s u + 16 * (d:ℝ)^4 := by
  let a (x : Site) := max (2*(s:ℝ)-‖x‖) 0
  have ha (x : Site) : 0 ≤ a x := le_max_right _ _
  have h₀ : a z ≤ a u + d := by
    apply max_le _ (add_nonneg (ha _) (Nat.cast_nonneg _))
    have h₁ : 2*(s:ℝ)-‖u‖ ≤ a u := le_max_left _ _
    linarith only [h₁,mem_box_norm.mp h,norm_le_norm_sub_add u z]
  change a z ^ 4 ≤ 16 * a u ^ 4 + _
  rcases le_total (d:ℝ) (a u) with hd|hd
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact (pow_le_pow_left₀ (ha z) (show a z ≤ 2*a u by linarith) 4).trans_eq (by ring)
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact (pow_le_pow_left₀ (ha z) (show a z ≤ 2*d by linarith) 4).trans_eq (by ring)

variable {I : Type} (p : I → Site) (s : ℕ) (w : List (Option I))

def touch (r : ℕ) := seen (box (2*s)) (fun z => target p z r) w

def cost (r : ℕ) := ∑ z ∈ touch p s w r, weight s z

theorem touch_mem {r : ℕ} {z : Site} (hz : z ∈ touch p s w r) :
    ∃ i : I, some i ∈ w ∧ p i-z ∈ box r := by
  obtain ⟨_,j,hj,hu⟩ := Finset.mem_filter.mp hz
  cases j with
  | none => exact False.elim hu
  | some i => exact ⟨i,hj,hu⟩

theorem shift_mem {R t : ℕ} {x z v : Site} (h : x-z ∈ box R) (hv : v ∈ box t) :
    x-v-z ∈ box (R+t) := by
  rw [mem_box_norm,Nat.cast_add,sub_right_comm]
  exact (norm_sub_le _ _).trans (add_le_add (mem_box_norm.mp h) (mem_box_norm.mp hv))

theorem pay {R t : ℕ} {z : Site} (hz : z ∈ touch p s w R) :
    ((box t).card:ℝ) * weight s z ≤
      16 * (∑ u ∈ touch p s w t, if u-z ∈ box (R+t) then weight s u else 0) +
      (box t).card * (16 * (↑(R+t : ℕ):ℝ)^4) := by
  obtain ⟨i,hi,he⟩ := touch_mem p s w hz
  have h := Finset.sum_le_sum (s := box t) fun v hv =>
    weight_move (s := s) (shift_mem he hv)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl)
  rw [← Finset.sum_filter_of_ne (s := box t) (p := fun v => p i-v ∈ box (2*s))
    (f := fun v => weight s (p i-v)) (fun _ _ h' => weight_mem h')]
  refine Finset.sum_le_sum_of_injOn (fun v => p i-v) (fun _ _ _ _ h' => sub_right_inj.mp h')
    ?_ (fun v hv => ?_) ?_
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hv',hm⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨hm,some i,hi,?_⟩
    change p i - (p i-v) ∈ box t
    rwa [sub_sub_cancel]
  · rw [ite_eq_left (shift_mem he (Finset.mem_filter.mp hv).1)]
  · exact fun _ _ _ => ite_nonneg (weight_nonneg _ _) le_rfl

end Choose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
