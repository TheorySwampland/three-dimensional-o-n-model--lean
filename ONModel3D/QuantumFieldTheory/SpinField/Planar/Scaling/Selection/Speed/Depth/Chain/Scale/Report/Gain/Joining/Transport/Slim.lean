module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Clip
import Mathlib.Tactic.Positivity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Decay
import Mathlib.Tactic.Linarith

@[expose] public section

/-! Remove a box projection before summing the later increments. The earlier increments of this difference vanish. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Finset MeasureTheory Reference
open Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Tier (lo Slim)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {V W : Hilbert p} {n r k : ℕ} {Y d D B ε δ : ℝ}

open Critical.Cut (box_subset)

theorem late_tail (hk : 2 ≤ k) (hd : 0 < d) (hV : NormLE p k B V)
    (hn : ∀ r ≥ n, lpNorm (lo hp (r+1) V - lo hp r V : Hilbert p) k p.toMeasure ≤
      B*exp (-(d*r))) :
    NormLE p k (2*B*(1-exp (-d))⁻¹*exp (-(d*n))) (V - lo hp n V) := by
  have hk' : 1 ≤ k := by omega
  have hb := lpNorm_nonneg.trans hV.2
  have small (m : ℕ) (hm : m ≤ n) : lo hp m (V - lo hp n V) = 0 := by
    rw [map_sub,lo,lo,(Hilbert.sample p hp).localize_small (box_subset hm),sub_self]
  have large (m : ℕ) (hm : n ≤ m) : lo hp m (V - lo hp n V) = lo hp m V - lo hp n V := by
    rw [map_sub,lo,lo,(Hilbert.sample p hp).localize_large (box_subset hm)]
  have h : Slim hp k d (2*B) (V - lo hp n V) := by
    refine ⟨(hV.sub (hV.localize hp hk' n) hk').mono (two_mul B).symm.le,fun r => ?_⟩
    rcases lt_or_ge r n with hr|hr
    · rw [small _ (by omega),small _ hr.le,sub_zero]
      exact (NormLE.zero p k).2.trans (by positivity)
    rw [large _ (by omega),large _ hr,sub_sub_sub_cancel_right]
    exact (hn r hr).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb
      (by norm_num : (1:ℝ) ≤ 2)) (Real.exp_pos _).le)
  have ht : NormLE p k (2*B*(1-exp (-d))⁻¹*exp (-(d*n)))
      ((V-lo hp n V) - lo hp n (V-lo hp n V)) := h.tail hk hd n
  rwa [small n le_rfl,sub_zero] at ht

theorem low_whole (hk : 2 ≤ k) (hd : 0 < d) (hV : NormLE p k B V)
    (hlo : NormLE p k D (lo hp n V))
    (hn : ∀ r ≥ n, lpNorm (lo hp (r+1) V - lo hp r V : Hilbert p) k p.toMeasure ≤
      B*exp (-(d*r))) :
    NormLE p k (2*B*(1-exp (-d))⁻¹*exp (-(d*n))+D) V := by
  have ht := (late_tail hk hd hV hn).add hlo (by omega)
  rwa [sub_add_cancel] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end

/-! Convert one accurate projection and the late increment estimate to a single exponential bound. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Finset MeasureTheory Reference
open Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Tier (lo Slim)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {V : Hilbert p} {n r k : ℕ} {Y d D B ε δ : ℝ}

open Real (log)
variable {b c C W L : ℝ} {i : ℕ}

def complete (d C L : ℝ) := 2*C*(1-exp (-d))⁻¹+L

def fee (b d C L : ℝ) := 2*b*complete d C L+C

theorem complete_nonneg (hd : 0 < d) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    0 ≤ complete d C L := by
  have he := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  unfold complete
  positivity

theorem entire (hb : 1 < b) (hk : 2 ≤ k) (hd : 0 < d) (hW : 0 ≤ W)
    (h : 32*log b ≤ d/2*W) (hC : 0 ≤ C)
    (hV : NormLE p k (C*level b i) V)
    (hlo : NormLE p k (L*rate b 12 i) (lo hp (radius W i) V))
    (hn : ∀ r ≥ radius W i, lpNorm (lo hp (r+1) V - lo hp r V : Hilbert p) k p.toMeasure ≤
      C*level b i*exp (-(d*r))) :
    NormLE p k (complete d C L * rate b 12 i) V := by
  refine (low_whole hk hd hV hlo hn).mono ?_
  rw [complete,add_mul]
  refine add_le_add ?_ le_rfl
  have hh := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  have hu := (late_decay (i := i) hb hd hW h le_rfl).trans
    (mul_le_of_le_one_right (rate_pos (zero_lt_one.trans hb) _ _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*C*(1-exp (-d))⁻¹)]

theorem slim (hb : 1 < b) (hk : 2 ≤ k) (hd : 0 < d) (hW : 0 ≤ W)
    (h : 32*log b ≤ d/2*W) (hc : 0 < c) (hc' : c ≤ d/2) (hw : c*(W+1) ≤ log b)
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hV : NormLE p k (C*level b i) V)
    (hlo : NormLE p k (L*rate b 12 i) (lo hp (radius W i) V))
    (hn : ∀ r ≥ radius W i, lpNorm (lo hp (r+1) V - lo hp r V : Hilbert p) k p.toMeasure ≤
      C*level b i*exp (-(d*r))) :
    Slim hp k c (fee b d C L * rate b 2 i) V := by
  have ht := entire hb hk hd hW h hC hV hlo hn
  have hb' := zero_lt_one.trans hb
  have hE := complete_nonneg hd hC hL
  have hu : complete d C L ≤ fee b d C L := (le_mul_of_one_le_left hE
    (by linarith only [hb] : 1 ≤ 2*b)).trans (le_add_of_nonneg_right hC)
  have hf := hE.trans hu
  refine ⟨ht.mono (mul_le_mul hu (rate_le hb.le (by decide) i) (rate_pos hb' _ _).le hf),
    fun r => ?_⟩
  rcases le_total r (radius W i) with hr|hr
  · refine (Tier.step_lp (by omega) ht r (r+1) (hp := hp)).2.trans ?_
    have ha := early_decay hb hc hW hw hr
    have hr' := rate_pos hb' 2 i
    unfold fee
    linarith only [mul_le_mul_of_nonneg_left ha hE,
      mul_nonneg (mul_nonneg hC hr'.le) (Real.exp_pos (-(c*r))).le]
  rw [mul_assoc]
  exact (hn r hr).trans (by
    rw [mul_assoc]
    exact mul_le_mul ((le_add_of_nonneg_left
      (by positivity : 0 ≤ 2*b*complete d C L)) : C ≤ fee b d C L)
      ((late_decay hb hd hW h hr).trans (mul_le_mul (rate_le hb.le (by decide : 2 ≤ 12) i)
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg r))))
        (Real.exp_pos _).le (rate_pos hb' _ _).le)) (mul_nonneg (level_pos hb' i).le (Real.exp_pos _).le) hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
