module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Remote
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! Sum the ordinary background column on the inner cube. Sliding
is needed only at a fixed multiple of the inner radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split

open StatisticalMechanics PhaseDiagram NonGaussian Bridge NearLeg
open Collision (State)
open Collision.Fusion (A B)
open Critical (slidingConstant slidingConstant_pos)
open Return (Active)

variable {ν : State} {u x y : Site} {S : Finset Site} {r : ℕ}
    {K G W T a : ℝ}

theorem local_sum (hν : Active ν) (hr : 0 < r) (hS : S ⊆ move u (box (8*r)))
    (w : Site) (hw : w ∈ S) :
    (∑ z ∈ S, twoPoint ν (w-z)) ≤ slidingConstant * 16^2 * (r:ℝ)^3 * A ν r := by
  let f (z : Site) := w-z
  have hf : Set.InjOn f ↑S := fun _ _ _ _ h => sub_right_inj.mp h
  have hs : S.image f ⊆ box (16*r) := by
    intro z hz₀
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hz₀
    have hw' := mem.mp (hS hw)
    have hz' := mem.mp (hS hz)
    rw [Critical.mem_box_norm,show f z = w-z from rfl,← dist_eq_norm]
    have h := dist_triangle_right w z u
    rw [dist_eq_norm w u,dist_eq_norm z u] at h
    push_cast at hw' hz' ⊢
    linarith only [hw',hz',h]
  have h : (∑ z ∈ S, twoPoint ν (w-z)) ≤ boxSum ν (16*r) := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hs
      (f := twoPoint ν) (fun z _ _ => hν.twoPoint_nonneg z)
    rw [Finset.sum_image hf] at hh
    exact hh
  refine (h.trans (Ratio.Window.box_multiple hν hr (by decide : 0 < 16))).trans_eq ?_
  rw [Nat.cast_ofNat,A]
  field_simp

def columnCost (K : ℝ) := 4 * (slidingConstant * 16^2 + 17^3 * factor * K^2)

theorem columnCost_pos (K : ℝ) : 0 < columnCost K := by
  have hs := slidingConstant_pos
  have hf := factor_pos
  unfold columnCost
  positivity

theorem window_sum (hν : Active ν) (hr : 0 < r) (hK : 0 < K)
    (hT : 0 < T) (hG : 0 < G) (hW : 0 < W) (ha : 0 < a)
    (hu : Remote ν x K G u)
    (hd : fourPoint ν x y u u ≤ T * G * W)
    (hS : S ⊆ move u (box (8*r)))
    (hrem : ∀ w ∈ S, Remote ν x K G w)
    (h : ∀ w ∈ S, (r:ℝ) ≤ ‖w-u‖ ∧ a * B ν r * twoPoint ν (x-u) ≤ fourPoint ν u u w x) :
    a * B ν r * (∑ w ∈ S, fourPoint ν x y u w) ≤
      columnCost K * (r:ℝ)^3 * A ν r * (T * G * W) := by
  have hs := slidingConstant_pos
  have hf := factor_pos
  have hA := hν.A_pos hr
  have hB : 0 < B ν r := hν.amplitude_pos _
  have h₁ (w) (hw : w ∈ S) : twoPoint ν (w-u) ≤ factor * A ν r :=
    Ratio.Mark.short_leg hν hr (by rw [dist_eq_norm]; exact (h _ hw).1)
  have h₂ (w) (hw : w ∈ S) : twoPoint ν (x-w) ≤ K^2 * twoPoint ν (x-u) := by
    rw [sq,mul_assoc]
    exact (hrem w hw).upper.trans (mul_le_mul_of_nonneg_left hu.lower hK.le)
  have hc : (S.card:ℝ) ≤ 17^3 * (r:ℝ)^3 := by
    refine (Nat.cast_le.mpr (Finset.card_le_card hS)).trans ?_
    rw [move,Finset.card_map]
    simpa only [Nat.cast_ofNat,show (2:ℝ)*8+1 = 17 by norm_num] using
      Stiffness.Compact.box_card_le 8 hr
  refine (visit hν y (by positivity) (by positivity) (by positivity) (by positivity)
    (fun w hw => (h w hw).2) h₁ h₂ (local_sum hν hr hS)).trans ?_
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hc (by positivity))) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  unfold columnCost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split
