module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Lift

/-! Compare the exact derivative on the incoming law with a finite column. The tail is charged before summing translated differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative

open Finset Filter MeasureTheory Reference Carrier
open Meet.Reading (Hilbert project positive)
open Meet.Restart
open Meet.Restart.Layer (translate difference difference_bound)
open Meet.Taylor (table loss loss_nonneg)
open Recovery.Letter (Word)
open Real (exp log)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {κ d D c C B ε : ℝ} {n R k : ℕ}

open Tier (Slim lo)
open Carrier.Balance (NormLE)

variable {hp : ∀ S x, 0 < entries p S x} {V W : Hilbert p}

omit [Fintype A] [MeasurableSingletonClass A] in
theorem block_norm (hh : Homogeneous p) (hk : 2 ≤ k) (hv : NormLE p k B V) (n : ℕ) :
    ‖blockSum hh n V‖ ≤ (box n).card * B := by
  rw [blockSum_apply]
  have hs := NormLE.sum (univ : Finset ↥(box n)) (by omega : 1 ≤ k)
    (fun u _ => hv.shift hh u.val)
  rw [card_univ,Fintype.card_coe] at hs
  exact (Meet.Reading.Orbit.Moment.two_le hk hs.1).trans hs.2

theorem tail (hd : 0 < d) :
    ∃ C > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p : Letters A} (hp : ∀ S x, 0 < entries p S x) (hh : Homogeneous p)
      {k n : ℕ} {D : ℝ} {V : Hilbert p}, 2 ≤ k → 0 < D → Slim hp k d D V →
    ‖Carrier.gradient hh (canon hp V) 0 - difference p 0 (blockSum hh n (lo hp n V))‖ ≤
      C * D * exp (-(d/4*n)) := by
  obtain ⟨M,hM,hm⟩ := layer_budget (half_pos hd)
  have he : 0 < 1-exp (-(d/2)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hd]))
  refine ⟨2*M*exp d*(1-exp (-(d/2)))⁻¹,by positivity,?_⟩
  intro A _ _ _ p hp hh k n D V hk hD hv
  have hf := hv.decays (by omega) hd
  have hi : (0:Site) ∈ box 0 := Critical.mem_box_norm.mpr (by simp)
  have h₀ := touch_summable hh (half_pos hd) hk hf 0
  have h₁ : 16*n/16 = n := by omega
  have h₂ : (∑' r, touch hh (canon hp V) 0 r) =
      (∑ r ∈ range (n+1), touch hh (canon hp V) 0 r) + reserve hh (canon hp V) 0 (16*n) := by
    rw [reserve,h₁]
    exact (h₀.sum_add_tsum_nat_add _).symm
  rw [initial hp hh,← touch_gradient hh (half_pos hd) hk hf hi,h₂,map_add,map_sum,
    add_sub_cancel_left]
  obtain ⟨_,hs,hb⟩ := hm hh hk (by positivity) hf (Nat.zero_le (16*n))
  refine (difference_bound _ _).trans ((mul_le_mul_of_nonneg_left
    ((Meet.Reading.Orbit.Moment.two_le hk hs).trans hb) zero_le_two).trans_eq ?_)
  push_cast
  rw [show d/2/32*(16*(n:ℝ)) = d/4*n by ring]
  ring

theorem incoming (hd : 0 < d) :
    ∃ C > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p : Letters A} (hp : ∀ S x, 0 < entries p S x) (hh : Homogeneous p)
      {k n : ℕ} {D B : ℝ} {V W : Hilbert p}, 2 ≤ k → 0 < D → Slim hp (2*k) d D V →
      lo hp n W = W → NormLE p k B (V-W) →
    ‖Carrier.gradient hh (canon hp V) 0 - difference p 0 (blockSum hh n W)‖ ≤
      C * D * exp (-(d/4*n)) + 2*((box n).card*B) := by
  obtain ⟨C,hC,h⟩ := tail hd
  refine ⟨C,hC,?_⟩
  intro A _ _ _ p hp hh k n D B V W hk hD hv hw h₀
  have hh' := h hp hh (n := n) (by omega : 2 ≤ 2*k) hD hv
  have hu := h₀.localize hp (by omega) n
  rw [map_sub,hw] at hu
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hh' ?_)
  rw [← map_sub,← map_sub]
  exact (difference_bound _ _).trans
    (mul_le_mul_of_nonneg_left (block_norm hh hk hu n) zero_le_two)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end
