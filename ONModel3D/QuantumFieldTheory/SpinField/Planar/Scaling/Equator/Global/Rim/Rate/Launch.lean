module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Coarse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The seam estimate gives a coarse bound for all smaller squares.
Enlarging the square while keeping the test fixed then gives the
initial rate by summing the costs up to the vanishing exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate

open Real Filter
open scoped Topology

theorem launch {F : ℝ → ℝ → ℝ → ℝ} {κ c C D q₀ : ℝ}
    (hk : (1:ℝ)/8 ≤ κ) (hc : 0 < c) (hu : c ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 0 < q₀) (hqc : 2*q₀ ≤ c)
    (ho : Ordered F) (he : Expansion F κ c C D q₀) (hs : Seam F q₀) (hv : Vanish F) :
    Start F q₀ := by
  obtain ⟨ρ,G,hρ,ht,hG,h₁,h₂⟩ := hs
  obtain ⟨A,hA,ha⟩ := coarse (f := fun u => F u (u/8) (q₀*u)) hρ ht hG h₁ h₂
  let B := D + A + C*(D+A)
  have hB : 0 ≤ B := by unfold B; positivity
  have hsum : D+A ≤ B := le_add_of_nonneg_right (by positivity)
  have hD' : D ≤ B := (le_add_of_nonneg_right hA).trans hsum
  have hA' : A ≤ B := (le_add_of_nonneg_left hD).trans hsum
  have hC' : C*(D+A) ≤ B := le_add_of_nonneg_left (add_nonneg hD hA)
  obtain ⟨M,hM,hm⟩ := tail_bound hB
  refine ⟨M,hM,fun r q hr hp hq' => ?_⟩
  have hq₁ : q₀ ≤ 1 := by linarith only [hu,hqc]
  have hz := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).atTop_mul_const hr
  let x := fun j : ℕ => F (2^j*r) (r/8) (q*r)
  have hx : Tendsto x atTop (𝓝 0) := (hv r (q*r) hr (mul_pos hp hr)).comp hz
  have hx₀ : x 0 = F r (r/8) (q*r) := by simp [x]
  rw [← hx₀]
  refine hm r q hr hp (hq'.trans hq₁) x hx fun j => ?_
  let u := 2^j*r
  let v := q/2^j
  have hu' : 0 < u := by unfold u; positivity
  have hv' : 0 < v := by unfold v; positivity
  have hs' : v ≤ q₀ := (div_le_self hp.le (one_le_pow₀ one_le_two)).trans hq'
  have hw : r/8 ≤ κ*u := by
    rw [div_eq_mul_one_div,mul_comm]
    exact mul_le_mul hk (le_mul_of_one_le_left hr.le (one_le_pow₀ one_le_two)) hr.le
      (by linarith only [hk])
  have hb (t : ℝ) (ht : 0 < t) (hle : t ≤ u) :
      F t (t/8) (q₀*t) ≤ A*(1+u)^(1/16:ℝ) :=
    (ha t ht).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
      (add_le_add_right hle 1) (by norm_num)) hA)
  have hh := he u (r/8) v _ hu' (by positivity) hw hv' hs' (by positivity) hb
  have hscl : v*u = q*r := by
    unfold u v
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have hnext : 2*u = 2^(j+1)*r := by unfold u; rw [pow_succ',mul_assoc]
  rw [hscl,hnext] at hh
  have hc' : 0 < c*u := mul_pos hc hu'
  have htip : 2*v^2*u ≤ q₀*(c*u) := by
    rw [← mul_assoc q₀,show 2*v^2 = v*(2*v) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hs'
      ((mul_le_mul_of_nonneg_left hs' zero_le_two).trans hqc) (by positivity) hq.le) hu'.le
  have hsmall := ho (c*u) (c*u/8) (c*u/8) (2*v^2*u) (q₀*(c*u))
    hc' (by positivity) le_rfl (by linarith only [hc']) (by positivity) htip
    (mul_le_of_le_one_left hc'.le hq₁)
  have htip' := (hsmall.trans (hb _ hc' (mul_le_of_le_one_left hu'.le hu))).trans
    (mul_le_mul_of_nonneg_right hA' (by positivity))
  refine hh.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (min_le_min htip' ?_) (by norm_num : (0:ℝ) ≤ 4))) ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD' (by positivity))
      (sq_nonneg u)
  have hd := le_mul_of_one_le_right hD (one_le_rpow (le_add_of_nonneg_right hu'.le)
    (show (0:ℝ) ≤ 1/16 by norm_num))
  have ha' := add_le_add hd (le_refl (A*(1+u)^(1/16:ℝ)))
  rw [← add_mul] at ha'
  refine (mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ C*v*(1+|log v|))).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hv'.le) (by positivity))
    (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate
end
