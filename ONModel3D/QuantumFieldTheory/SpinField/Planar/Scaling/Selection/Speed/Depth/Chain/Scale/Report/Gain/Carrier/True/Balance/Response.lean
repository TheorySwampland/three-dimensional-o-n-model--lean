module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Disclosure
import Mathlib.Tactic.Ring

/-! Subtract the two posterior updates on the same input observable.
The only first order term left is a covariance under the receiving law. -/

@[expose] public section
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

open Meet.Taylor (logChange)

theorem cov_neg {X Y : Type} [Fintype X] (p : Law X) (u : X → Y) (f g : X → ℝ) :
    cov p u f (fun x => -g x) = fun x => -cov p u f g x := by
  have h := cov_sub p u f (fun _ => 0) g
  rw [cov_known p (g := fun _ => 0) (fun _ _ _ => rfl) f] at h
  simpa only [zero_sub,Pi.zero_apply] using h

def combined (G : Book F U) (μ : Schedule) (p : Law (↥V → F))
    (v : Site) (F₀ : (↥V → F) → ℝ) (x : ↥V → F × U) :=
  F₀ (Prod.fst ∘ x) + changeAt G μ p v x

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {K : F → Law U} {b : U → A} {r : Route A F} {G : Book F U}

theorem Track.posterior (t : Track A r K b G) (p : Law (↥V → F)) (F₀ : (↥V → F) → ℝ)
    (x : ↥V → F × U) :
    expect (tape p K) (lastWord b) (fun z => F₀ (Prod.fst ∘ z)) x =
      (p.posterior (batch r.kernel) (lastWord b x)).mean F₀ := by
  rw [(t.image p).expect,poster_test,tape_mean,div_eq_iff
    ((p.bind (batch r.kernel)).positive _).ne',mul_comm,Law.posterior_mean]
  refine congrArg p.mean (funext fun w => ?_)
  have he := (batch_image t.channel w).mean fun z => if z = lastWord b x then F₀ w else 0
  refine Eq.trans ?_ (he.trans ?_)
  · refine congrArg (batch K w).mean (funext fun z => ?_)
    by_cases hz : b ∘ z = lastWord b x
    · have hz' : lastWord b (weave w z) = lastWord b x := hz
      exact (ite_eq_left hz').trans (ite_eq_left hz).symm
    have hz' : lastWord b (weave w z) ≠ lastWord b x := hz
    exact (ite_eq_right hz').trans (ite_eq_right hz).symm
  · simp [Law.mean]

theorem Track.value (t : Track A r K b G) (μ : Schedule) (p : Law (↥V → F))
    (v : Site) (F₀ : (↥V → F) → ℝ) (x : ↥V → F × U) :
    expect (tape p K) (lastWord b) (combined G μ p v F₀) x =
      (p.posterior (batch r.kernel) (lastWord b x)).mean F₀ +
        routeSource μ v (p.bind (batch r.kernel)) r p (lastWord b x) := by
  unfold combined
  rw [expect_add,t.posterior,(t.image p).expect]
  exact congrArg ((p.posterior (batch r.kernel) (lastWord b x)).mean F₀ + ·)
    (t.conditioned μ v p _ _)

theorem Track.response (t : Track A r K b G) (μ : Schedule) {p q : Law (↥V → F)}
    {v : Site} {k : ℕ} {B d M : ℝ} (hv : v ∈ V) (hc : Close p q k B d) (hk : 0 < k)
    {F₀ : (↥V → F) → ℝ} (hM : 0 ≤ M) (hb : ∀ x, |combined G μ p v F₀ x| ≤ M) :
    Moment (tape q K) k (8*(M + r.length)*charge B d) (fun x =>
      ((p.posterior (batch r.kernel) (lastWord b x)).mean F₀ +
        routeSource μ v (p.bind (batch r.kernel)) r p (lastWord b x)) -
      ((q.posterior (batch r.kernel) (lastWord b x)).mean F₀ +
        routeSource μ v (q.bind (batch r.kernel)) r q (lastWord b x)) -
      cov (tape q K) (lastWord b) (combined G μ p v F₀)
        (fun z => logChange p q (Prod.fst ∘ z)) x) := by
  have he := (hc.swap.tape K).response hk (lastWord b) hM hb
  have hu := t.drift μ hv hc.swap hk
  have hsum := (he.add hu hk).mono (N := 8*(M+r.length)*charge B d) (le_of_eq (by ring))
  have hl : logChange (tape q K) (tape p K) = fun z => -logChange p q (Prod.fst ∘ z) :=
    funext fun z => (tape_log q p K z).trans (log_swap p q _)
  refine hsum.dom fun x => ?_
  rw [← t.value μ p v F₀ x,← t.value μ q v F₀ x,hl,cov_neg,← abs_neg]
  refine le_of_eq (congrArg abs ?_)
  unfold combined
  simp only [expect_add,expect_sub]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
