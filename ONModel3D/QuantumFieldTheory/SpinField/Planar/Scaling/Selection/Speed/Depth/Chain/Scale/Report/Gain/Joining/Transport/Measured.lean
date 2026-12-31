module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Orbit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! On the observed box, compare each term under the actual output law. Change the law only after the three bounded target terms have been combined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Symmetric Respects Slim lo)
open History (Stage)
open Passage (Tables Process projectedCost)
open Joining.Projection (Certified Bounds forcing)
open Real (exp log)
open scoped Classical

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m k M i : ℕ} {a : Bounds} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {ρ : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A ρ J b G}
    {β : Group3 →* Equiv.Perm A} {q : Letters A} {hq : Trace.Strict q}
    {x : Process β a t s} {v : Hilbert (x.law 0)}
    {B D W H L T c : ℝ}

theorem tables_box {n : ℕ} {δ : ℝ} (h : Tables x hq i n δ) :
    Near (table (x.law i) (x.strict i) (box n)) (table q hq (box n)) δ := by
  have hn := (Nat.le_add_left n m).trans (child_room m n)
  intro B f hB hf
  exact Near.image h.fine (table_image (x.strict i) hn) (table_image hq hn) hB hf

omit [Nonempty A] in
theorem projected_bound (hs : Symmetric β q) (hK : Respects β K)
    (hq : Trace.Strict q) {Z : Hilbert q} {n : ℕ}
    (hz : ∀ y, |reading hq n Z y| ≤ H) (y : Word A n) :
    |reading hq n (hs.projection hK Z) y| ≤ H := by
  have hc : (0:ℝ) < Fintype.card Group3 := Nat.cast_pos.mpr Fintype.card_pos
  rw [projected_reading hs hK hq Z n,Tier.average_apply,abs_mul,abs_of_pos (inv_pos.mpr hc)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun _ _ => hz _)) (inv_pos.mpr hc).le).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hc.ne']

def exponent (a : Bounds) (k : ℕ) := min (a.c/k) (a.decay k/2)

theorem exponent_pos (a : Bounds) (hk : 0 < k) : 0 < exponent a k :=
  lt_min (div_pos a.terminal (by positivity)) (half_pos (a.decay_pos hk))

local notation "Z₀" => forcing hq hq J b s a.j
local notation "A₀" => a.amount A U m s.length k
local notation "F₀" => a.sensitivity A U m s.length + 4*a.height A U m s.length

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem measured (hr : ρ.kernel = rule hc 0) (hs : Certified a hq hq (rule hc 0) J b s)
    (hfix : K.push q = q) (hK : Respects β K) (hsym : Symmetric β q)
    (hb : 1 < B) (hk : 2 ≤ k) (hm : 32*k+1 ≤ M)
    (hD : 0 ≤ D) (hW : 2*D+40 ≤ W) (hw : 32*log B ≤ exponent a k/2*W)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (ha : Accurate x.strict q B D (x.orbit hK v) k L)
    (ht : ∀ i, Tables x hq i (radius W i) (H*rate B M i))
    (i : ℕ) (hcard : ((box (radius W i)).card:ℝ)*B⁻¹^i ≤ T) :
    let X := target x.strict q B D (x.orbit hK v)
    NormLE q k (lowPrice B (box m).card L H (F₀) (A₀) (1+H*(1+T))*rate B 12 i)
      (lo hq (radius W i)
        (X (i+1) - Carrier.advance hs.fine hq hfix (X i) - hsym.projection hK Z₀)) := by
  have hb' := zero_lt_one.trans hb
  have hk' : 0 < k := by omega
  have hw' : 0 ≤ W := by linarith only [hD,hW]
  have hm' : 32*k ≤ M := by omega
  have hi := room hD hW i
  have hn : radius D i ≤ radius W i := by omega
  have hu := radius_succ hw' i
  have h₁ := ha.predicted (fun j => tables_box (ht j)) hb hk' hm' hH
    (by linarith only [hD,hW]) (i+1) _ hu
  rw [x.orbit_succ] at h₁
  have he := mul_nonneg (by positivity : 0 ≤ 1+H*(1+T)) (rate_pos hb' 32 i).le
  obtain ⟨h₂,h₃⟩ := (ht i).comparison hr hs hk he (joint_rate hb hH hT hm hk' i hcard)
  have hv := level_pos hb' i
  have hv' := level_pos hb' (i+1)
  have hx := clipped_bound x.strict q hb D (x.orbit hK v) i
  have hy := clipped_bound x.strict q hb D (x.orbit hK v) (i+1)
  have hd := Near.advance_prediction h₂ (x.fit i).fine hs.fine (x.strict (i+1)) hq
    (x.push i) hfix hk' he (mul_nonneg zero_le_two hv.le) hn hx (ha i)
  have hz := projected_moment (x.symmetric _) hsym hK hk' h₃
  have hμ : Near (table (x.law (i+1)) (x.strict (i+1)) (box (radius W i)))
      (table q hq (box (radius W i))) (((1+H)*rate B 32 i)^k) :=
    Near.mono (Near.image (tables_box (ht (i+1))) (table_image _ hu) (table_image _ hu))
      ((mul_le_mul_of_nonneg_left (rate_succ hb.le M i) hH).trans
        (rate_root hb.le hH hk' hm' i))
  have hF : 0 ≤ (F₀) := add_nonneg (a.sensitivity_pos A U m s.length).le
    (mul_nonneg (by norm_num) (a.height_pos A U m s.length).le)
  have h₅ := a.sensitivity_pos A U m s.length
  have h₆ := a.height_pos A U m s.length
  have hm₀ : ∀ y, |reading hq (radius W i) Z₀ y| ≤ 2*(F₀) := fun y =>
    (hs.force_bound _ y).trans (by linarith only [h₅,h₆])
  unfold Process.addition at h₁
  have hmeas := projected_error (V := x.step i (x.orbit hK v i)) (W := (x.symmetric (i+1)).projection hK (x.input i))
    (X := target x.strict q B D (x.orbit hK v) (i+1))
    (U := Carrier.advance hs.fine hq hfix (target x.strict q B D (x.orbit hK v) i))
    (Z := hsym.projection hK Z₀) hk' (mul_nonneg (by positivity : 0 ≤ 1+H)
    (rate_pos hb' 32 i).le) hμ h₁ hd hz (mul_nonneg zero_le_two hv'.le)
    (reading_bound hq hy (radius W i)) (advance_bound hc hs.fine hq hq hfix hn hx)
    (projected_bound hsym hK hq hm₀) (by positivity) (mul_nonneg zero_le_two hF)
  have hfast : 12*log B ≤ a.decay k*W := by
    have hδ := a.decay_pos hk'
    have hr' := mul_le_mul_of_nonneg_right (min_le_right (a.c/k) (a.decay k/2)) hw'
    unfold exponent at hw
    linarith only [hw,hr',Real.log_pos hb,mul_nonneg hδ.le hw']
  exact hmeas.mono (low_cost hb (Nat.cast_nonneg _) hL hH hF
    (a.amount_pos A U m s.length k).le (by positivity)
    (exp_radius hb' (a.decay_pos hk') hw' (m := 12) (by norm_num; exact hfast) i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
