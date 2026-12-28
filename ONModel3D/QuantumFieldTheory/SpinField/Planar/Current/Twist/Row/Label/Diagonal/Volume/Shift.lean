module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Witness
import Mathlib.Tactic.Abel

/-! Translate the free two-leg estimate to every mark of a small
window. The two endpoints lie in a common annulus, independent of
the translation and of the location of the mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Collision.Fusion.Estimate (far H)
open Critical (mem_box_norm)
open NonGaussian

def shell (s : ℕ) := box (8*s) \ box s

variable {s : ℕ} {x u : Site}

theorem small_norm (hx : x ∈ box (s/4)) : ‖x‖ ≤ (s:ℝ) / 4 :=
  (mem_box_norm.mp hx).trans (by simpa using (Nat.cast_div_le (α := ℝ) (m := s) (n := 4)))

theorem shell_far (hx : x ∈ box (s/4)) (hu : u ∈ shell s) : (s:ℝ) / 2 ≤ dist x u := by
  have hh := not_le.mp (mt mem_box_norm.mpr (Finset.mem_sdiff.mp hu).2)
  have hd := dist_triangle u x 0
  rw [dist_comm u x,dist_zero_right,dist_zero_right] at hd
  linarith only [small_norm hx,hh,hd,Nat.cast_nonneg (α := ℝ) s]

theorem shift_mem (hs : 0 < s) (hx : x ∈ box (s/4)) (hu : u ∈ box (5*s/2)) :
    x + (u - far s) ∈ shell s := by
  have ht : 0 < (s:ℝ) := by positivity
  have hf : ‖far s‖ = 4 * (s:ℝ) := by
    rw [far, Pi.norm_single, Int.norm_eq_abs]
    push_cast
    exact abs_of_nonneg (by positivity)
  have hw : ‖u‖ ≤ 5 * (s:ℝ) / 2 := by
    refine (mem_box_norm.mp hu).trans (Nat.cast_div_le.trans ?_)
    push_cast
    exact le_rfl
  rw [shell, Finset.mem_sdiff, mem_box_norm, mem_box_norm]
  push_cast
  have h₁ := norm_sub_le u (far s)
  have h₂ := norm_add_le x (u - far s)
  have h₃ := norm_sub_le (x + u) (x + (u - far s))
  rw [show x + u - (x + (u - far s)) = far s by abel] at h₃
  constructor
  · linarith only [h₁,h₂,small_norm hx,hw,hf,ht]
  · exact not_le.mpr (by linarith only [h₃,norm_add_le x u,small_norm hx,hw,hf,ht])

theorem shell_lower (β : Band) (d : ℝ) (hs : 0 < s) (hx : x ∈ box (s/4)) :
    (∑ u ∈ box (5*s/2), ∑ v ∈ box (5*s/2), apart d (XY.freeState β) (far s) u v) ≤
      ∑ u ∈ shell s, ∑ v ∈ shell s, apart d (XY.freeState β) x u v := by
  let f (u : Site) := x + (u - far s)
  have hf : Function.Injective f := fun _ _ he => sub_left_inj.mp (add_left_cancel he)
  have hi : (box (5*s/2)).image f ⊆ shell s :=
    Finset.image_subset_iff.mpr (fun _ hu => shift_mem hs hx hu)
  have hn (i u v : Site) : 0 ≤ apart d (XY.freeState β) i u v := apart_nonneg (in_band β.property).1.le ..
  refine Finset.sum_le_sum_of_injOn f hf.injOn hi (fun u _ => ?_)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => hn ..)
  refine Finset.sum_le_sum_of_injOn f hf.injOn hi (fun v _ => ?_) (fun _ _ _ => hn ..)
  have h := Return.Active.band β
  have he : dist (f u) (f v) = dist u v := by
    unfold f
    rw [dist_add_left, dist_eq_norm, dist_eq_norm,
      show u - far s - (v - far s) = u - v by abel]
  rw [apart, apart, he]
  split
  · rw [H, H, Return.Label.center h (far s), Return.Label.center h x]
    simp only [f, add_sub_cancel_left, le_refl]
  · exact le_rfl

theorem sample_lower {β : Band} (hs : 0 < s) {S : Finset Site} (hS : S ⊆ box (s/4))
    {a d : ℝ} (hl : a ≤ ∑ u ∈ box (5*s/2), ∑ v ∈ box (5*s/2),
      apart d (XY.freeState β) (far s) u v) :
    (S.card:ℝ) * a ≤ ∑ u ∈ shell s, ∑ v ∈ shell s, ∑ x ∈ S, apart d (XY.freeState β) x u v := by
  have h := Finset.sum_le_sum (s := S) fun _ hx => hl.trans (shell_lower β d hs (hS hx))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm] at h
  exact h.trans_eq (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
