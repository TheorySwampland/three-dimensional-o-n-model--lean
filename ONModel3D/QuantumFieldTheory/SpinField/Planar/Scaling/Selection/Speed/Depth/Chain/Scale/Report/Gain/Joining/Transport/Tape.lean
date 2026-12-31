module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Account

/-! A bounded block observable can be predicted from the terminal letters of either joint table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Finset Carrier.Balance
open UniqueCFT.Report (Law)
open scoped Classical

variable {F A : Type} [Fintype F] [Fintype A] {T : Finset Site}
    {p q : Law (↥T → F)} {K J : F → Law A} {k : ℕ} {B ε : ℝ}

theorem tape_poster (p : Law (↥T → F)) (K : F → Law A) (f : (↥T → F) → ℝ)
    (y : ↥T → A) :
    poster (tape p K) (p.bind (batch K)) (fun x => Prod.snd ∘ x)
      (fun x => f (Prod.fst ∘ x)) y = (p.posterior (batch K) y).mean f := by
  rw [poster_test,tape_mean,div_eq_iff ((p.bind (batch K)).positive _).ne',mul_comm,
    Law.posterior_mean]
  refine congrArg p.mean (funext fun x => ?_)
  refine Eq.trans (b := (batch K x).mean (fun z => if z = y then f x else 0))
    (congrArg _ (funext fun z => ?_)) ?_
  · by_cases h : z = y
    · rw [ite_eq_left (show Prod.snd ∘ weave x z = y from h),ite_eq_left h]
      rfl
    rw [ite_eq_right (show Prod.snd ∘ weave x z ≠ y from h),ite_eq_right h]
  simp [Law.mean]

theorem Near.batch_prediction (h : Near (tape p K) (tape q J) (ε^k))
    (hk : 0 < k) (he : 0 ≤ ε) (hB : 0 ≤ B) {f : (↥T → F) → ℝ} (hf : ∀ x, |f x| ≤ B) :
    Moment (p.bind (batch K)) k (2*B*ε)
      (fun y => (p.posterior (batch K) y).mean f - (q.posterior (batch J) y).mean f) := by
  simpa only [tape_poster] using h.posterior hk he hB
    (f := fun x => f (Prod.fst ∘ x)) (fun _ => hf _) (tape_second p K) (tape_second q J)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
