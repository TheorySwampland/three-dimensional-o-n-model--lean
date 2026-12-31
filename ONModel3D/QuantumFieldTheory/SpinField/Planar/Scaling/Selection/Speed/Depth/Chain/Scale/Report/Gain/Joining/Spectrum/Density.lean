module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A radius linear in the number of steps absorbs the full block
volume of the discarded tail. The polynomial price on the remaining
cylinder costs half of the damping exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}

section

def Cut (m a : ℕ) (c C d H : ℝ) (L : ℕ) : Prop :=
  ∀ t : ℕ, C*(1+((L*t:ℕ):ℝ))^a*exp (-(c*t)) +
    ((box m).card:ℝ)^t*((1-exp (-d))⁻¹*exp (-(d*((L*t:ℕ):ℝ)))) ≤ H*exp (-(c/2*t))

theorem linear_radius (c : ℝ) (hd : 0 < d) (hB : 0 ≤ B) :
    ∃ L : ℕ, ∀ t : ℕ, B^t*exp (-(d*((L*t:ℕ):ℝ))) ≤ exp (-(c*t)) := by
  obtain ⟨L,hL⟩ := exists_nat_ge ((B+c)/d)
  have hs := (div_le_iff₀ hd).mp hL
  have hb : B ≤ exp B := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp B)
  refine ⟨L,fun t => ?_⟩
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB hb t) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg t : (0:ℝ) ≤ t)]

theorem polynomial_radius (a L : ℕ) (hc : 0 < c) :
    ∃ B > (0:ℝ), ∀ t : ℕ, (1+((L*t:ℕ):ℝ))^a * exp (-(c*t)) ≤ B * exp (-(c/2*t)) := by
  obtain ⟨D,hD,hd⟩ := power_decay a hc
  refine ⟨(1+(L:ℝ))^a*D,by positivity,fun t => ?_⟩
  have he : 1+((L*t:ℕ):ℝ) ≤ (1+(L:ℝ))*(1+(t:ℝ)) := by
    rw [Nat.cast_mul]
    linarith only [(Nat.cast_nonneg L : (0:ℝ) ≤ L),(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he a)
    (Real.exp_pos _).le).trans ?_
  rw [mul_pow,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd _ (Nat.cast_nonneg _)) (by positivity)

theorem cut (m a : ℕ) (hc : 0 < c) (hC : 0 < C) (hd : 0 < d) :
    ∃ H > (0:ℝ), ∃ L : ℕ, Cut m a c C d H L := by
  obtain ⟨L,hl⟩ := linear_radius (c/2) hd (Nat.cast_nonneg (box m).card : (0:ℝ) ≤ _)
  obtain ⟨B,hB,hb⟩ := polynomial_radius a L hc
  have ht : 0 < 1-exp (-d) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  refine ⟨C*B+(1-exp (-d))⁻¹,by positivity,L,fun t => ?_⟩
  rw [add_mul,mul_assoc C,mul_assoc C,mul_left_comm (((box m).card:ℝ)^t)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hb t) hC.le)
    (mul_le_mul_of_nonneg_left (hl t) (inv_nonneg.mpr ht.le))

end

/-! The input may have infinitely many layers. Each power only
uses the damping estimate on a single finite cylinder. -/

section

variable {x : Base β K p}

variable {L : Submodule ℝ (Hilbert p)} {H : ℝ} {N : ℕ}

theorem Damping.extend (h : Damping x L k a c C) (hs : Cut m a c C d H N)
    (hd : 0 < d) (hk : 2 ≤ k) (hv : Admitted x V) (ht : Slim x.strict (4*k) d D V) (t : ℕ) :
    ∃ W ∈ L, NormLE p k (H*exp (-(c/2*t))*D) ((x.step^t) V - W) := by
  have hk' : 0 < k := by omega
  let n := N*t
  obtain ⟨W,hw,h₁⟩ := h t n _ (hv.localize n) (cut_fixed x n V) D
    (lp_localize x.strict (by omega) _ ht.whole)
  have h₂ := power_bound x hk' ((slim_lower ht (by omega) (by omega : k ≤ 4*k)).tail hk hd n) t
  refine ⟨W,hw,?_⟩
  rw [power_split x n t V,add_sub_right_comm]
  refine (h₁.add h₂ hk').mono ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hs t) ht.nonneg)
  unfold n
  ring

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum
end
