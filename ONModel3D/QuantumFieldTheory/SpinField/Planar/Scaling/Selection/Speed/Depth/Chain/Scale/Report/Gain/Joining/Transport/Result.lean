module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Slim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The clipped orbit satisfies the stationary recursion with an exponentially localized remainder. All constants are chosen independently of the receiving law. -/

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

def spatial (a : Bounds) (k : ℕ) (B W : ℝ) := min (exponent a k/2) (log B / (W+1))

theorem spatial_pos (a : Bounds) (hk : 0 < k) (hb : 1 < B) (hW : 0 ≤ W) :
    0 < spatial a k B W :=
  lt_min (half_pos (exponent_pos a hk)) (div_pos (Real.log_pos hb) (by positivity))

def upper (a : Bounds) (A U : Type) [Fintype A] [Nonempty A] [Fintype U] [Nonempty U]
    (m n k : ℕ) (B : ℝ) :=
  envelope B (box m).card a.C (projectedCost (a.decay k) (2*a.amount A U m n k))

def lowerCost (a : Bounds) (A U : Type) [Fintype A] [Nonempty A] [Fintype U] [Nonempty U]
    (m n k : ℕ) (B L H T : ℝ) :=
  lowPrice B (box m).card L H (a.sensitivity A U m n+4*a.height A U m n)
    (a.amount A U m n k) (1+H*(1+T))

def expense (a : Bounds) (A U : Type) [Fintype A] [Nonempty A] [Fintype U] [Nonempty U]
    (m n k : ℕ) (B L H T : ℝ) :=
  fee B (exponent a k) (upper a A U m n k B) (lowerCost a A U m n k B L H T)

theorem upper_pos (a : Bounds) (A U : Type) [Fintype A] [Nonempty A] [Fintype U] [Nonempty U]
    (m n : ℕ) (hk : 0 < k) (hb : 1 < B) : 0 < upper a A U m n k B := by
  have he := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (half_pos (a.decay_pos hk))))
  have h₀ := a.amount_pos A U m n k
  refine envelope_pos hb (Nat.cast_nonneg _) a.shield ?_
  unfold projectedCost
  positivity

theorem lowerCost_nonneg (a : Bounds) (A U : Type) [Fintype A] [Nonempty A] [Fintype U] [Nonempty U]
    (m n k : ℕ) (B : ℝ) (hL : 0 ≤ L) (hH : 0 ≤ H) (hT : 0 ≤ T) :
    0 ≤ lowerCost a A U m n k B L H T :=
  low_nonneg (Nat.cast_nonneg _) hL hH
    (add_nonneg (a.sensitivity_pos A U m n).le (mul_nonneg (by norm_num)
      (a.height_pos A U m n).le)) (a.amount_pos A U m n k).le (by positivity)

theorem expense_pos (a : Bounds) (A U : Type) [Fintype A] [Nonempty A] [Fintype U] [Nonempty U]
    (m n : ℕ) (hk : 0 < k) (hb : 1 < B) (hL : 0 ≤ L) (hH : 0 ≤ H) (hT : 0 ≤ T) :
    0 < expense a A U m n k B L H T := by
  have hp := upper_pos a A U m n hk hb
  have hb' := zero_lt_one.trans hb
  have hc := complete_nonneg (exponent_pos a hk) hp.le (lowerCost_nonneg a A U m n k B hL hH hT)
  unfold expense fee
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hc) hp

local notation "Z₀" => forcing hq hq J b s a.j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem transported (hr : ρ.kernel = rule hc 0) (hs : Certified a hq hq (rule hc 0) J b s)
    (hfix : K.push q = q) (hK : Respects β K) (hsym : Symmetric β q)
    (hb : 1 < B) (hk : 2 ≤ k) (hm : 32*k+1 ≤ M)
    (hD : 0 ≤ D) (hW : 2*D+40 ≤ W) (hw : 32*log B ≤ exponent a k/2*W)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (ha : Accurate x.strict q B D (x.orbit hK v) k L)
    (ht : ∀ i, Tables x hq i (radius W i) (H*rate B M i))
    (hcard : ∀ i, ((box (radius W i)).card:ℝ)*B⁻¹^i ≤ T) (i : ℕ) :
    let X := target x.strict q B D (x.orbit hK v)
    Slim hq k (spatial a k B W) (expense a A U m s.length k B L H T * rate B 2 i)
      (X (i+1) - Carrier.advance hs.fine hq hfix (X i) - hsym.projection hK Z₀) := by
  have hk' : 0 < k := by omega
  have hw' : 0 ≤ W := by linarith only [hD,hW]
  have hc' : 0 < W+1 := by positivity
  have he := exponent_pos a hk'
  have hu := (upper_pos a A U m s.length hk' hb).le
  have hl := lowerCost_nonneg a A U m s.length k B hL hH hT
  have hz := Passage.project_slim hsym hK hk (a.decay_pos hk') (hs.centered hk).2.1
  have hx := clipped_bound x.strict q hb D (x.orbit hK v)
  have hV := wide_norm hs.fine hq hfix hk' hb a.shield (hx i) (hx (i+1)) hz
  have hread := measured hr hs hfix hK hsym hb hk hm hD hW hw hH hT hL ha ht i (hcard i)
  refine slim hb hk he hw' hw (spatial_pos a hk' hb hw') (min_le_left ..)
    ((le_div_iff₀ hc').mp (min_le_right ..)) hu hl hV hread ?_
  intro r hr'
  have hj := room hD hW i
  have hn : 2*radius D i + 32 ≤ r := hj.1.trans hr'
  exact late_increment t hr hs.fine hq hfix hk hb a.shield (by omega) (hj.2.trans hr')
    (hx i) hz (hs.terminal (Nat.le_succ r) hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
