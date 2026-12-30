module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Track

/-! The sum over positions is the log probability change of the whole
word. Conditioning one position on the output recovers the finite source. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Tier (Route)
open Meet.Taylor (table)
open Real (log)
open scoped Classical

variable {F C A : Type} [Fintype F] [Fintype C] [Fintype A] {V : Finset Site}

open MeasureTheory

variable {U : Type} [Fintype U]

theorem mixed_empty (p : Law (↥V → F)) (K : F → Law C) (x : ↥V → F) (z : ↥V → C) :
    mixedMass p K x z ∅ = (p.bind (batch K)).mass z := by
  simp only [mixedMass,notMem_empty,ite_false]
  rfl

omit [Fintype F] in
theorem indicator_product (x y : ↥V → F) :
    ∏ i, (if x i = y i then (1:ℝ) else 0) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem mixed_full (p : Law (↥V → F)) (K : F → Law C) (x : ↥V → F) (z : ↥V → C) :
    mixedMass p K x z V = p.mass x := by
  have he (w : ↥V → F) : (∏ i, if i.val ∈ V then (if w i = x i then (1:ℝ) else 0)
      else (K (w i)).mass (z i)) = if w = x then 1 else 0 := by
    refine Eq.trans (prod_congr rfl fun i _ => ?_) (indicator_product w x)
    exact ite_eq_left i.property
  simp only [mixedMass,he]
  simp [Law.mean]

theorem exchange_sum (μ : Schedule) (p : Law (↥V → F)) (K : F → Law C)
    (x : ↥V → F) (z : ↥V → C) :
    ∑ v ∈ V, exchange μ v p K x z =
      log ((p.bind (batch K)).mass z) - log (p.mass x) := by
  simpa only [exchange,Schedule.change,mixed_empty,mixed_full] using
    μ.telescope V (fun S => log (mixedMass p K x z S))

section

variable {Z Y : Type} [Fintype Z] [Fintype Y]

theorem poster_test (p : Law Z) (q : Law Y) (a : Z → Y) (g : Z → ℝ) (y : Y) :
    poster p q a g y = (p.mean fun x => if a x = y then g x else 0) / q.mass y := by
  simp only [poster,Meet.Prefix.collect,Law.mean,sum_filter,mul_ite,mul_zero]

end

private theorem first_cost {J : C → Law U} {b : U → A} {H : C → Law A}
    (h : ∀ z (g : A → ℝ), (J z).mean (g ∘ b) = (H z).mean g)
    (μ : Schedule) (v : Site) (p : Law (↥V → F)) (q : Law (↥V → A)) (K : F → Law C) (y : ↥V → A) :
    poster (tape p (extendBy K J)) q (lastWord (b ∘ Prod.snd))
      (fun x => μ.change V v (page K V p (front x) V)) y =
        stepSource μ v p K (fun z => (H z).mass) q y := by
  rw [poster_test,extended_mean,stepSource]
  refine congrArg (· / q.mass y) (congrArg p.mean (funext fun x =>
    congrArg (batch K x).mean (funext fun z => ?_)))
  have he := (batch_image h z).mean fun u => if u = y then exchange μ v p K x z else 0
  simp only [page_change]
  refine he.trans ?_
  simp [Law.mean,batch,Law.array]

private theorem poster_plus {Z Y : Type} [Fintype Z] [Fintype Y] (p : Law Z) (q : Law Y)
    (a : Z → Y) (f g : Z → ℝ) (y : Y) :
    poster p q a (fun x => f x + g x) y = poster p q a f y + poster p q a g y := by
  simp only [poster,Meet.Prefix.collect,mul_add,sum_add_distrib,add_div]

private theorem poster_pull {Z Y W : Type} [Fintype Z] [Fintype Y] [Fintype W]
    {p : Law Z} {r : Law W} {a : Z → W} (h : Image p r a)
    (q : Law Y) (b : W → Y) (f : W → ℝ) (y : Y) :
    poster p q (b ∘ a) (f ∘ a) y = poster r q b f y := by
  rw [poster_test,poster_test]
  exact congrArg (· / q.mass y) (h.mean fun w => if b w = y then f w else 0)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {K : F → Law U} {b : U → A} {r : Route A F} {G : Book F U}

theorem Track.telescope (t : Track A r K b G) (μ : Schedule) (p : Law (↥V → F))
    (x : ↥V → F × U) :
    ∑ v ∈ V, μ.change V v (G V p x V) =
      log ((p.bind (batch r.kernel)).mass (lastWord b x)) - log (p.mass (Prod.fst ∘ x)) := by
  induction t with
  | last K =>
    simp only [page_change]
    exact exchange_sum μ p K _ _
  | @next F C U _ _ _ _ _ _ _ _ _ _ _ _ K r J b G _ ih =>
    simp only [prepend_change,page_change,sum_add_distrib]
    rw [exchange_sum,ih,batch_steps]
    change log ((p.bind (batch K)).mass (Prod.fst ∘ Prod.snd ∘ x)) -
        log (p.mass (Prod.fst ∘ x)) +
        (log ((p.bind (batch (fun f => (K f).bind r.kernel))).mass
          (lastWord (b ∘ Prod.snd) x)) - log ((p.bind (batch K)).mass (Prod.fst ∘ Prod.snd ∘ x))) = _
    exact sub_add_sub_cancel' ..

theorem Track.conditioned (t : Track A r K b G) (μ : Schedule) (v : Site)
    (p : Law (↥V → F)) (q : Law (↥V → A)) (y : ↥V → A) :
    poster (tape p K) q (lastWord b) (fun x => μ.change V v (G V p x V)) y =
      routeSource μ v q r p y := by
  induction t with
  | last K =>
    rw [poster_test,tape_mean,routeSource,stepSource]
    simp only [page_change,indicator_product,ite_mul,one_mul,zero_mul]
    rfl
  | @next F C U _ _ _ _ _ _ _ _ _ _ _ _ K r J b G h ih =>
    simp only [prepend_change]
    rw [poster_plus,first_cost h.channel,routeSource,Pi.add_apply]
    refine congrArg (stepSource μ v p K (fun z => (r.kernel z).mass) q y + ·) ?_
    exact (poster_pull (tail_image p K J) q (lastWord b)
      (fun z => μ.change V v (G V (p.bind (batch K)) z V)) y).trans (ih _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
