module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Edge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local form of the inward approximation at a true
circle. It moves each marked point radially by exactly the
distance of the inward approximation, on either side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut

open Set Metric

variable {N A : Set ℂ} {p c x z : ℂ} {d s R a : ℝ}

def shift (x p : ℂ) (s : ℝ) := x + (s/dist x p) • (x-p)

theorem shift_dist (s : ℝ) (h : 0 < dist x p) : dist (shift x p s) x = |s| := by
  rw [shift,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_div,
    abs_of_pos h,← dist_eq_norm,div_mul_cancel₀ _ h.ne']

theorem shift_radial (h : 0 < dist x p) (hs : 0 ≤ dist x p+s) :
    dist (shift x p s) p = dist x p+s := by
  have he : shift x p s - p = (1+s/dist x p) • (x-p) := by
    rw [shift,add_sub_right_comm,add_smul,one_smul]
  have ht : 0 ≤ 1+s/dist x p := by
    rw [← div_self h.ne',← add_div]
    exact div_nonneg hs h.le
  rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg ht,← dist_eq_norm,
    add_mul,one_mul,div_mul_cancel₀ _ h.ne']

theorem closed_inside (hs : 0 ≤ s) (hx : s < dist x p) :
    closedBall x s ⊆ ball p R ↔ x ∈ ball p (R-s) := by
  constructor
  · intro h
    have h₀ := hs.trans_lt hx
    have hd := mem_ball.mp (h (show shift x p s ∈ closedBall x s by
      rw [mem_closedBall,shift_dist s h₀,abs_of_nonneg hs]))
    rw [shift_radial h₀ (add_nonneg h₀.le hs)] at hd
    exact mem_ball.mpr (by linarith only [hd])
  intro h y hy
  exact mem_ball.mpr (by linarith only [mem_ball.mp h,mem_closedBall.mp hy,dist_triangle y x p])

theorem closed_outside (hs : 0 ≤ s) (hx : s < dist x p) :
    closedBall x s ⊆ (closedBall p R)ᶜ ↔ x ∈ (closedBall p (R+s))ᶜ := by
  simp only [subset_def,mem_compl_iff,mem_closedBall,not_le]
  constructor
  · intro h
    have h₀ := hs.trans_lt hx
    have hd := h (shift x p (-s)) (by rw [shift_dist _ h₀,abs_neg,abs_of_nonneg hs])
    rw [shift_radial h₀ (by linarith only [hx])] at hd
    linarith only [hd]
  intro h y hy
  have he := dist_triangle x y p
  rw [dist_comm x y] at he
  linarith only [h,he,hy]

theorem bed_iff (ho : IsOpen N) :
    x ∈ bed N c d s ↔ closedBall x s ⊆ N ∩ ball c d := by
  change s < infDist x (N ∩ ball c d)ᶜ ↔ _
  constructor
  · intro h
    exact fun _ hy => ball_infDist_compl_subset
      (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hy) h))
  intro h
  obtain ⟨y,hy,he⟩ := (ho.inter isOpen_ball).isClosed_compl.exists_infDist_eq_dist
    (nonempty_compl.mpr (proper N c d)) x
  rw [he,dist_comm]
  exact lt_of_not_ge fun hh => hy (h (mem_closedBall.mpr hh))

theorem local_bed (ho : IsOpen N) (hc : N ∩ ball z a = A ∩ ball z a)
    (hz : dist x z + s < a) (hd : dist x c + s < d) :
    x ∈ bed N c d s ↔ closedBall x s ⊆ A := by
  have hi (y : ℂ) (hy : y ∈ closedBall x s) : y ∈ ball z a := mem_ball.mpr
    (by linarith only [mem_closedBall.mp hy,hz,dist_triangle y x z])
  rw [bed_iff ho]
  constructor
  · intro h y hy
    exact (show y ∈ A ∩ ball z a from hc ▸ (show y ∈ N ∩ ball z a from ⟨(h hy).1,hi y hy⟩)).1
  intro h y hy
  refine ⟨?_,mem_ball.mpr (by linarith only [mem_closedBall.mp hy,hd,dist_triangle y x c])⟩
  exact (show y ∈ N ∩ ball z a from hc.symm ▸ (show y ∈ A ∩ ball z a from ⟨h hy,hi y hy⟩)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut
end
