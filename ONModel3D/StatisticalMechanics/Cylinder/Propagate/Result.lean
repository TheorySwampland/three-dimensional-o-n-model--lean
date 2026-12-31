module

public import ONModel3D.StatisticalMechanics.Cylinder.Propagate.Endpoint
public import ONModel3D.StatisticalMechanics.Cylinder.Frequency.Definition
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Wave
import Mathlib.Tactic

/-! Propagate the weighted high-field estimate down to the lower endpoint
using the sign of the coefficient of the linearized equation. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate

open Filter Shape
open Excess (upper upper_pos lower lower_pos)

variable {N L : ℕ+} {M : ℕ} [NeZero M] {β ρ m d : ℝ}

private theorem remainder (L : ℕ+) {t A : ℝ} (ht : 0 < t) (hA : 0 < A)
    (hd' : d < 1/1000) :
    2 * (2 * upper d L ^ 2 * (A * (L.val:ℝ)^(-(1/100):ℝ)) +
        A * (L.val:ℝ)^(-(1/200):ℝ)) * (upper d L - t) ≤ 6*A * (L.val:ℝ)^(-d/2) := by
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ ht.le) (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (cube_bound L hd') (by positivity : 0 ≤ 4*A)
  have h₂ := mul_le_mul_of_nonneg_left (linear_bound L hd') (by positivity : 0 ≤ 2*A)
  convert add_le_add h₁ h₂ using 1 <;> ring

theorem weighted (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ) (hm : 0 < m)
    (hd : 0 < d) (hd' : d < 1/1000) (he : Expansion N β ρ m M d)
    (hn : Normalized N β ρ m M d) (hb : BulkLimit N β ρ) :
    Weighted N β ρ m M d := by
  have hc := calibration hN hβ hρ hm hd hd' he hn hb
  obtain ⟨C,hC,hc⟩ := endpoint hρ hm hd hd' he hn hc
  obtain ⟨A,hA,ha⟩ := hn
  refine ⟨C+6*A,by positivity,?_⟩
  filter_upwards [hc,ha] with L hL haL t ht j hj k hk
  let f (s : ℝ) := scaledSpectrum N L β ρ m M s j k
  let F (s : ℝ) := s^2 * (f s - 1/(wave M k + s))
  let E := 2 * upper d L ^ 2 * (A * (L.val:ℝ)^(-(1/100):ℝ)) + A * (L.val:ℝ)^(-(1/200):ℝ)
  have ht₀ := (lower_pos d L).trans_le ht.1
  have hT := upper_pos d L
  have hb : |F t| ≤ |F (upper d L)| + 2*E*(upper d L - t) := by
    refine backward ht.2 (by unfold E; positivity) ?_
    intro s hs
    have hs₀ := ht₀.trans_le hs.1
    have hi : s ∈ Set.Icc (lower d L) (2 * upper d L) :=
      ⟨ht.1.trans hs.1,hs.2.trans (le_mul_of_one_le_left hT.le one_le_two)⟩
    obtain ⟨hu,hv,hf⟩ := haL s hi
    obtain ⟨hp,hp',z,hz,he⟩ := hf j hj k hk
    obtain ⟨v,hdv,hv'⟩ := comparison hs₀ (wave_nonneg M k) hu hp hp' hz he
    refine ⟨v,hdv,le_trans (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))) hv'⟩
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀.le hs.2 _) zero_le_two)
      (by positivity)) hv
  rw [Shape.target,ite_eq_right hj,Shape.propagator,add_mul,add_mul]
  refine hb.trans (add_le_add (hL j hj k) ((remainder L ht₀ hA hd').trans ?_))
  rw [mul_right_comm (6*A)]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (height_ge k))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate
