module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Transfer every allowed screen to the receiving law using a high likelihood moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics NonGaussian
open Recovery.Letter (Word)
open Tier (Route)
open Meet.Taylor (table logChange)
open Real (log exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {F U A : Type} [Fintype F] [Fintype U] [Fintype A]
    [MeasurableSpace F] [MeasurableSingletonClass F] [Nonempty F]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty U]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {P : Precision} {s n N k l j : ℕ} {p q : Marginals F} {J : F → Law U}
    {b : U → A} {G : Book F U} {μ : Schedule} {r : Route A F}
    {B a d D : ℝ} {v : Site} {f g : Word F s → ℝ}

omit [MeasurableSpace F] [MeasurableSingletonClass F] [Nonempty F]
  [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty U] in
theorem Parcel.history {u w : Law (Word F n)} (h : Parcel P u w k l) (J : F → Law U) :
    Parcel P (tape u J) (tape w J) k l := by
  obtain ⟨t,M,hm,he⟩ := h
  refine ⟨t,M,?_,he⟩
  simp only [show logChange (tape u J) (tape w J) =
    fun z => logChange u w (Prod.fst ∘ z) from funext (tape_log u w J)]
  exact ((tape_first w J).moment _).mpr hm

theorem Precision.screen_high (hn : (n:ℝ) ≤ P.H) (hD : 0 ≤ D) (hu : D ≤ P.H)
    (he : exp (-(d/k*s)) ≤ P.E) :
    (1+4*P.H)*((1+n*D)*exp (-(d/k*s))) ≤ P.err 5 := by
  have h₁ : 1+4*P.H ≤ P.H^2 := by
    refine le_trans ?_ (P.increase (by norm_num : (5:ℝ) ≤ 256) 1)
    rw [pow_one]
    linarith only [P.one]
  have h₂ : 1+(n:ℝ)*D ≤ P.H^3 := by
    have hh := mul_le_mul hn hu hD P.pos.le
    rw [← sq] at hh
    exact P.plus (i := 0) (by rw [pow_zero]) hh
  rw [← mul_assoc,Precision.err,show (5:ℕ) = 2+3 from rfl,pow_add]
  exact mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (P.pow_pos _).le)
    he (Real.exp_pos _).le (mul_nonneg (P.pow_pos _).le (P.pow_pos _).le)

structure Relay (P : Precision) (μ : Schedule) (r : Route A F)
    (J : F → Law U) (b : U → A) (G : Book F U) (p q : Marginals F) (k s N : ℕ) : Prop where
  track : Track A r J b G
  source : Coherent p
  target : Coherent q
  pos : 0 < k
  large : 16 ≤ s
  within : Within P N
  cap : ∀ j ≤ N, ∀ x W S, |G (box j) (p j) x W S| ≤ P.H
  estimate : ∀ {n j : ℕ} {v : Site} {W : Finset Site}, n ≤ N → s ≤ j → Window n j v W →
    Moment (tape (q n) J) k (P.err 6) (fun x =>
      changeAt G μ (p n) v x - localChange G μ (p n) W v x)

theorem Relay.of_parcel (t : Track A r J b G) (hp : Coherent p) (hq : Coherent q)
    (hk : 0 < k) (hs : 16 ≤ s) (hw : Within P N) (hr : (r.length:ℝ) ≤ P.H)
    (hc : ∀ j ≤ N, ∀ x W S, |G (box j) (p j) x W S| ≤ P.H)
    (hd : 0 < d) (hD : 0 ≤ D) (hu : D ≤ P.H) (he : exp (-(d/k*s)) ≤ P.E)
    (hm : ∀ n, routeScreen μ n d D r (p n)) (h : ∀ n ≤ N, Parcel P (p n) (q n) k 0) :
    Relay P μ r J b G p q k s N := by
  refine ⟨t,hp,hq,hk,hs,hw,hc,?_⟩
  intro n j v W hn hj hW
  have hl := (t.local_moment (hm n) hW hk hD P.pos.le (hc n hn)).mono
    (Precision.screen_high hr hD hu ((Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (by positivity)))).trans he))
  refine ((h n hn).history J).apply hl hk (j := 3) fun x => ?_
  have hv := hW.2.2.2.1
  have hv' := hW.2.2.2.2.1 hv
  have ho : 2*P.H ≤ P.H^2 := by
    simpa only [pow_one] using P.increase (by norm_num : (2:ℝ) ≤ 256) 1
  exact P.abs_sub ((μ.change_bound hv' (hc n hn x (box n))).trans ho)
    ((μ.change_bound hv (hc n hn x W)).trans ho)

theorem Relay.budget (h : Relay P μ r J b G p q k s N)
    (hl : s ≤ l) (hn : 8*l+l ≤ N) (hN : N ≤ 128*l) :
    ScreenBudget P μ r J b G p q k l N :=
  ⟨h.track,h.source,h.pos,h.large.trans hl,hn,hN,h.within,h.cap,
    fun hj => h.estimate le_rfl (hl.trans hj)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
