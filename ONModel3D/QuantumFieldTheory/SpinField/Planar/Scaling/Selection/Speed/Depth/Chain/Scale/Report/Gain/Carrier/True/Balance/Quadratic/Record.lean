module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Insertion
import Mathlib.Tactic.Positivity

/-! Price each change of the disclosure schedule in the receiving law.
Near the center, the comparison uses a translated copy of one small word.
Far from the center it uses only the exterior. -/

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
    {P : Precision} {s N k : ℕ} {p q : Marginals F} {J : F → Law U}
    {b : U → A} {G : Book F U} {μ : Schedule} {r : Route A F}
    {B a d D : ℝ} {v : Site} {f g : Word F s → ℝ}

structure ScreenBudget (P : Precision) (μ : Schedule) (r : Route A F)
    (J : F → Law U) (b : U → A) (G : Book F U) (p q : Marginals F) (k s N : ℕ) : Prop where
  track : Track A r J b G
  coherent : Coherent p
  pos : 0 < k
  large : 16 ≤ s
  size : 8*s+s ≤ N
  limit : N ≤ 128*s
  within : Within P N
  cap : ∀ j ≤ N, ∀ x W S, |G (box j) (p j) x W S| ≤ P.H
  estimate : ∀ {j : ℕ} {v : Site} {W : Finset Site}, s ≤ j → Window N j v W →
    Moment (tape (q N) J) k (P.err 6) (fun x =>
      changeAt G μ (p N) v x - localChange G μ (p N) W v x)

theorem ScreenBudget.of_close (t : Track A r J b G) (hp : Coherent p)
    (hk : 0 < k) (hs : 16 ≤ s) (hn : 8*s+s ≤ N) (hN : N ≤ 128*s)
    (hw : Within P N) (hr : (r.length:ℝ) ≤ P.H)
    (hc : ∀ j ≤ N, ∀ x W S, |G (box j) (p j) x W S| ≤ P.H)
    (hd : 0 < d) (hD : 0 ≤ D) (hu : D ≤ P.H) (he : exp (-(d/k*s)) ≤ P.E)
    (hm : routeScreen μ N d D r (p N)) (h : Close (p N) (q N) k B a)
    (ha : a^2 ≤ P.err 2) :
    ScreenBudget P μ r J b G p q k s N := by
  refine ⟨t,hp,hk,hs,hn,hN,hw,hc,?_⟩
  intro j v W hj hW
  refine (t.receive hm hW hk hD h P.pos.le (hc N le_rfl)).mono
    (Precision.screen_bound hr hD hu ?_ ha)
  exact (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (by positivity)))).trans he

theorem ScreenBudget.near (h : ScreenBudget P μ r J b G p q k s N) (hv : v ∈ box (8*s)) :
    Moment (tape (q N) J) k (P.err 6) (fun x =>
      changeAt G μ (p N) v x - placed (changeAt G μ (p s) 0) N v x) := by
  have hw := move_inside hv h.size
  have hz : (0:Site) ∈ box s := Critical.mem_box_norm.mpr (by simp)
  have hl : Window N s v (StatisticalMechanics.move v (box s)) := by
    refine ⟨h.large,by have := h.size; omega,h.limit,?_,hw,.inl rfl⟩
    simpa only [add_zero] using (mem_move v 0).mpr hz
  have he := h.track.change_crop (h.coherent hw) μ hz
  simp only [add_zero] at he
  simpa only [placed,dite_eq_left hw,localChange,he] using h.estimate le_rfl hl

def exteriorPart (G : Book F U) (μ : Schedule) (p : Law (Word F N))
    (s : ℕ) (v : Site) := localChange G μ p (box N \ box (4*s)) v

theorem ScreenBudget.far (h : ScreenBudget P μ r J b G p q k s N)
    (hv : v ∈ box N \ box (8*s)) :
    Moment (tape (q N) J) k (P.err 6) (fun x =>
      changeAt G μ (p N) v x - exteriorPart G μ (p N) s v x) ∧
    Outside (3*s) (exteriorPart G μ (p N) s v) ∧
    ∀ x, |exteriorPart G μ (p N) s v x| ≤ P.H^2 := by
  obtain ⟨hvn,hvo⟩ := mem_sdiff.mp hv
  have hv' : v ∈ box N \ box (4*s) :=
    mem_sdiff.mpr ⟨hvn,fun hi => hvo (box_subset (by omega) hi)⟩
  have hw : Window N (4*s) v (box N \ box (4*s)) := by
    have h₁ := h.large
    have h₂ := h.size
    have h₃ := h.limit
    refine ⟨by omega,by omega,by omega,hv',sdiff_subset,.inr ⟨rfl,?_⟩⟩
    rwa [← mul_assoc]
  refine ⟨h.estimate (by omega) hw,?_,?_⟩
  · intro x y e
    refine congrArg (μ.change _ v) (h.track.agree _ ?_)
    exact fun i hi => e i fun h' => (mem_sdiff.mp hi).2 (box_subset (by omega) h')
  · intro x
    exact (μ.change_bound hv' (h.cap N le_rfl x _)).trans
      (by simpa only [pow_one] using P.increase (by norm_num : (2:ℝ) ≤ 256) 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
