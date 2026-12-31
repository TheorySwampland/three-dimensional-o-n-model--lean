module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Shield

@[expose] public section

/-! One crude coefficient controls both the full residual and the increments after the observation window. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Real (exp log)
variable {b d c C S F : ℝ} {i r : ℕ}

def envelope (b C S F : ℝ) := 2*b^20+2*C+4*C*(1+S)+F

theorem envelope_pos (hb : 1 < b) (hC : 0 ≤ C) (hS : 0 ≤ S) (hF : 0 ≤ F) :
    0 < envelope b C S F := by
  have hb' := zero_lt_one.trans hb
  unfold envelope
  positivity

theorem level_one (hb : 1 < b) (i : ℕ) : 1 ≤ level b i :=
  one_le_pow₀ (one_le_pow₀ hb.le)

theorem envelope_norm (hb : 1 < b) (hC : 0 ≤ C) (hS : 0 ≤ S) (hF : 0 ≤ F) (i : ℕ) :
    2*level b (i+1) + C*(2*level b i) + F ≤ envelope b C S F * level b i := by
  have hh := mul_le_mul_of_nonneg_left (level_one hb i) hF
  have h₀ := level_pos (zero_lt_one.trans hb) i
  rw [show level b (i+1) = b^20*level b i from pow_succ' _ _,envelope]
  linarith only [hh,show 0 ≤ C*(1+S)*level b i by positivity]

theorem envelope_step (hb : 1 < b) (hC : 0 ≤ C) (hS : 0 ≤ S) (hF : 0 ≤ F)
    (i r : ℕ) :
    2*(C*(2*level b i))*((1+S)*exp (-(c*r)))+F*exp (-(d*r)) ≤
      envelope b C S F * level b i * exp (-(min c d * r)) := by
  have hn := level_pos (zero_lt_one.trans hb) i
  have he (t : ℝ) (ht : min c d ≤ t) : exp (-(t*r)) ≤ exp (-(min c d *r)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)))
  have h₁ := mul_le_mul_of_nonneg_left (he c (min_le_left ..))
    (by positivity : 0 ≤ C*level b i*(1+S))
  have h₂ := mul_le_mul (le_mul_of_one_le_right hF (level_one hb i)) (he d (min_le_right ..))
    (Real.exp_pos _).le (by positivity)
  unfold envelope
  linarith only [h₁,h₂,show 0 ≤ (2*b^20+2*C)*level b i*exp (-(min c d * r)) by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end

/-! Control the late increments before applying any smallness assumption on the measured residual. -/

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

open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine group)
open Meet.Reading (project)
open Meet.Terminal (rule)
open Critical.Cut (box_subset)

variable [Nonempty A] {m N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {f : Word A n → ℝ} {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U]
    [MeasurableSingletonClass U] {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {ρ : Tier.Route A (Word A m)} {c C : ℝ}

variable {Z : Hilbert q} {j i : ℕ} {B F : ℝ} {g : Word A j → ℝ}

theorem late_increment (t : Carrier.Balance.Track A ρ J b G) (hr : ρ.kernel = rule hc 0)
    (hh : Homogeneous q) (hq : ∀ S x, 0 < entries q S x) (ht : K.push q = q)
    (hk : 2 ≤ k) (hB : 1 < B) (hC : 0 ≤ C) (hn : n ≤ r) (hj : j ≤ r)
    (hf : ∀ y, |f y| ≤ 2*level B i) (hz : Slim hq k d F Z)
    (hs : Carrier.Balance.Shield (tape (blockTable q hq m (r+1)) J)
      (b ∘ Prod.snd) n (box_subset (Nat.le_succ r)) (C*exp (-(c*r)))) :
    let X := (Hilbert.tests q).expand (box j) g -
      Carrier.advance hh hq ht ((Hilbert.tests q).expand (box n) f) - Z
    lpNorm (lo hq (r+1) X - lo hq r X : Hilbert q) k q.toMeasure ≤
      envelope B (box m).card C F * level B i * exp (-(min (c/k) d * r)) := by
  have hk' : 0 < k := by omega
  have hU := shield_increment t hr hh hh hq hq ht hk' hn (Nat.le_succ r)
    (mul_pos two_pos (level_pos (zero_lt_one.trans hB) i)) hf hC hs
  have hZ : NormLE q k (F*exp (-(d*r))) (lo hq (r+1) Z - lo hq r Z) :=
    ⟨(Tier.step_lp hk' hz.whole r (r+1) (hp := hq)).1,hz.step r⟩
  exact (residual_increment hk' (fixed_expand hq g) hj hU hZ).2.trans
    (envelope_step hB (Nat.cast_nonneg _) hC hz.nonneg i r)

omit [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem wide_norm (hh : Homogeneous q) (hq : ∀ S x, 0 < entries q S x) (ht : K.push q = q)
    (hk : 0 < k) (hB : 1 < B) (hC : 0 ≤ C)
    (hf : ∀ y, |f y| ≤ 2*level B i) (hg : ∀ y, |g y| ≤ 2*level B (i+1))
    (hz : Slim hq k d F Z) :
    NormLE q k (envelope B (box m).card C F * level B i)
      ((Hilbert.tests q).expand (box j) g -
        Carrier.advance hh hq ht ((Hilbert.tests q).expand (box n) f) - Z) := by
  have hv := level_pos (zero_lt_one.trans hB) i
  have hw := level_pos (zero_lt_one.trans hB) (i+1)
  exact (residual_norm hh hq ht hk (by positivity) hf (by positivity) hg hz.whole).mono
    (envelope_norm hB (Nat.cast_nonneg _) hC hz.nonneg i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
