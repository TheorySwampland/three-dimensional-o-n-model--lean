module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Fine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Charge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A finite chain of ordinary conditional expectations preserves
both input moments. Restrict it to a small panel before pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Finset MeasureTheory Reference NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Reverse (normAt normAt_nonneg normAt_mono lift clipped_contract mass)
open Real (exp)
open Meet.Green (discount discount_pos)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N M i d k s l n t j o : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A}
    {κ a ε γ B C D P c ω : ℝ} {ν : ProbabilityMeasure Ω}
    {F : Reverse.Row A s} {G : ℕ → Reverse.Row A s}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)

set_option maxHeartbeats 650000 in
theorem pass (hN : N ≤ s) (hstep : ∀ j < i, K.push (q j) = q (j+1))
    (hk : 2 ≤ k) (hc' : 0 < c) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hF : Fine (q i) k d (t+1) l D F)
    (hsp : ∀ j, ∀ hj : N ≤ j, 2*N ≤ j → i ≤ j → 4 ≤ j →
      ∀ f : Reverse.Test A N,
        normAt (q i) k (Reverse.band hc hκ hq hj i f) ≤
          C*exp (-(c*j))*normAt (q 0) (2*k) f)
    (f : Reverse.Test A N) (ha : a ∈ Set.Ioc (0:ℝ) 1) (hB : 0 ≤ B)
    (hf : normAt (q 0) (2*k) f ≤ B) (hx : normAt (q 0) 1 f ≤ a^(t+1+l)*B) :
    |F (Spatial.clipped hc hκ hq hN f i)| ≤
      D*(1+C)*overhead d t c*(1+((2*N+i+4:ℕ):ℝ))^d*(a^t*B) := by
  let m := min s (2*N+i+4)
  have hm : N ≤ m := le_min hN (by omega)
  let V (j : ℕ) := if h : N ≤ j ∧ j ≤ s then
    F (lift h.2 (Spatial.clipped hc hκ hq h.1 f i)) else 0
  have hv (j : ℕ) (h : N ≤ j) (hs : j ≤ s) :
      V j = F (lift hs (Spatial.clipped hc hκ hq h f i)) := dite_eq_left ⟨h,hs⟩
  rw [← Reverse.lift_self (Spatial.clipped hc hκ hq hN f i),← hv _ hN le_rfl]
  have ho := overhead_pos d t c
  have hu : D*(1+C)*overhead d t c*(1+(m:ℝ))^d*(a^t*B) ≤
      D*(1+C)*overhead d t c*(1+((2*N+i+4:ℕ):ℝ))^d*(a^t*B) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr (min_le_right _ _))) d)
      (by positivity)) (mul_nonneg (pow_nonneg ha.1.le _) hB)
  refine (accumulate (t := t) hc' ha.1 ha.2 hB
    (show 0 ≤ D*(1+C) by positivity) (min_le_left s (2*N+i+4)) V (d := d) ?_ ?_).trans hu
  · intro j hj hs
    rw [hv _ (hm.trans hj) hs]
    refine (hF.mono hD le_rfl le_rfl le_rfl
      (le_mul_of_one_le_right hD (le_add_of_nonneg_right hC))) j hs _ a ha B hB ?_ ?_
    · exact (clipped_contract hc hκ hq (by omega) hstep (hm.trans hj) f).trans
        ((normAt_mono _ (by omega) _).trans hf)
    exact (clipped_contract hc hκ hq le_rfl hstep (hm.trans hj) f).trans hx
  intro j hj hs
  have hn := hm.trans hj
  rw [hv _ (Nat.le_succ_of_le hn) hs,hv _ hn hs.le]
  have he := hF.priced (by omega) _ hs (Reverse.band hc hκ hq hn i f)
  have hh := (hsp _ hn (by omega) (by omega) (by omega) f).trans
    (mul_le_mul_of_nonneg_left hf (by positivity))
  rw [Reverse.band_apply,map_sub,Reverse.lift_lift,map_sub] at he
  refine (he.trans (mul_le_mul_of_nonneg_left hh (by positivity))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) hD) (by positivity)) (by positivity))
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
