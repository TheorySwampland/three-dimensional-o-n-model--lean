module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Coordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A qualitative zero coordinate gives an exponentially small
coordinate on each large box by summing the successive layer bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting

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


open Spectrum (Base Band Admitted Damping)
variable {x : Base β K p} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α P R H : ℝ} {z : F}

open Meet.Reading.Orbit.Moment (two_le)

namespace Frame

variable {f : Frame x F} {N : ℕ}

omit [NormedSpace ℝ F] in
theorem price_tail {u : ℕ → F} (hc : 0 < c) (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ i : ℕ, ‖u (i+1)-u i‖ ≤ B*exp (-(c*i))) (n : ℕ) :
    ‖u n‖ ≤ seriesCost c B*exp (-(c*n)) := by
  let G (i : ℕ) := seriesCost c B*exp (-(c*i))
  have he : 0 < 1-exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  have hg (i : ℕ) : G i-G (i+1) = B*exp (-(c*i)) := by
    unfold G seriesCost
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,neg_add,Real.exp_add]
    have hi := mul_inv_cancel₀ he.ne'
    linear_combination B*exp (-(c*i))*hi
  have hm : Monotone (fun i => ‖u i‖-G i) := by
    apply monotone_nat_of_le_succ
    intro i
    have ht := (abs_norm_sub_norm_le (u (i+1)) (u i)).trans (h i)
    exact show ‖u i‖-G i ≤ ‖u (i+1)‖-G (i+1) by
      linarith only [neg_le_abs (‖u (i+1)‖-‖u i‖),ht,hg i]
  have ht : Tendsto (fun i => ‖u i‖-G i) atTop (𝓝 0) := by
    simpa only [norm_zero,sub_zero] using hu.norm.sub (Spectrum.exp_small hc (seriesCost c B))
  exact sub_nonpos.mp (ge_of_tendsto ht ((eventually_ge_atTop n).mono fun _ hi => hm hi))

def Envelope (a : ℕ) (c H : ℝ) : Prop :=
  ∀ i : ℕ, (1+((i+1:ℕ):ℝ))^a*exp (-(c*i)) ≤ H*exp (-(c/2*i))

theorem envelope (a : ℕ) (hc : 0 < c) : ∃ H > (0:ℝ), Envelope a c H := by
  obtain ⟨B,hB,hb⟩ := power_decay a hc
  refine ⟨2^a*B,by positivity,fun i => ?_⟩
  have ht : 1+((i+1:ℕ):ℝ) ≤ 2*(1+(i:ℝ)) := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.cast_nonneg i (α := ℝ)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht a)
    (Real.exp_pos _).le).trans ?_
  rw [mul_pow,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb i (Nat.cast_nonneg i)) (by positivity)

namespace Coordinates

variable (w : f.Coordinates a N C)

def observe (V : Hilbert p) (r : ℕ) := w.read r (lo x.strict r V)

omit [Nonempty A] in
theorem step (hC : 0 ≤ C) (hE : Envelope a c H) (hk : 2 ≤ k)
    (hv : Slim x.strict k c D V) (i : ℕ) :
    ‖w.observe V (i+1) - w.observe V i‖ ≤ C*H*D*exp (-(c/2*i)) := by
  have hl := Spectrum.cut_fixed x i V
  have hr : FixedOn x.strict (i+1) (lo x.strict i V) := fun r h => hl r (by omega)
  rw [observe,observe,← w.same (Nat.le_succ i) hl,← map_sub]
  have hb := (Tier.step_lp (hp := x.strict) (by omega) hv.whole i (i+1)).1
  refine (w.norm hC ((Spectrum.cut_fixed x (i+1) V).sub hr) hk ⟨hb,hv.step i⟩).trans ?_
  calc
    _ = C*D*((1+((i+1:ℕ):ℝ))^a*exp (-(c*i))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hE i) (mul_nonneg hC hv.nonneg)).trans_eq (by ring)

omit [Nonempty A] in
theorem tail (hC : 0 ≤ C) (hc : 0 < c) (hE : Envelope a c H) (hk : 2 ≤ k)
    (hv : Slim x.strict k c D V) (ht : Tendsto (w.observe V) atTop (𝓝 0)) (r : ℕ) :
    ‖w.observe V r‖ ≤ seriesCost (c/2) (C*H)*exp (-(c/2*r))*D := by
  refine (price_tail (half_pos hc) ht (w.step hC hE hk hv) r).trans_eq ?_
  unfold seriesCost
  ring

end Coordinates

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
