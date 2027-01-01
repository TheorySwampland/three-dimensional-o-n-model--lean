module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Compatible

/-! Cancel every derivative taken on the full physical domain before summing over degrees. Each support may have its own test and its own normal measure space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start (Operation weightedRead)
open Translation.Reversal (evaluate)

variable {W : Finset Site → Type} [∀ X, MeasurableSpace (W X)] {θ : Wide}
    {U : Finset Site} {t : ℝ}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : ℕ → ℕ → ℕ → G →ₗ[ℝ] ℝ}
    {P : ℕ → ℕ → ℕ → ℕ → G} {R : ℕ → Operation G}
    {T : ∀ X, Reading (W X)} {x : ∀ X, ℕ → N (W X)}

def panel (T : ∀ X, Reading (W X)) (θ : Wide)
    (x : ∀ X, ℕ → N (W X)) (z : ℂ) (X : Finset Site) : ℂ :=
  divided (T X) θ (x X) X.card z

theorem collect_all (h : ∀ n, (R n).Paired n (L n))
    (hp : ∀ n l, l ≤ n → Precision.Shuffle.follows n (R n) (P n l))
    (he : ∀ n a, a ≤ n → (∑ X ∈ U.powerset, t^a*N.eval _ (x X a) (T X θ (n-a))) =
      weightedRead (L n) (P n) t a (n-a))
    (n : ℕ) :
    ∑ X ∈ U.powerset, collected (T X) θ (x X) t n = L n 0 0 (P n n 0 0) := by
  simp only [collected]
  rw [sum_comm]
  refine Eq.trans ?_ ((h n).collect (P n) (hp n) t)
  refine sum_congr rfl fun a ha => ?_
  rw [← mul_sum,he n a (Nat.le_of_lt_succ (mem_range.mp ha))]

theorem real_read (h : ∀ n, (R n).Paired n (L n))
    (hp : ∀ n l, l ≤ n → Precision.Shuffle.follows n (R n) (P n l))
    (he : ∀ n a, a ≤ n → (∑ X ∈ U.powerset, t^a*N.eval _ (x X a) (T X θ (n-a))) =
      weightedRead (L n) (P n) t a (n-a))
    (hs : ∀ X ∈ U.powerset, HasSum (fun n => (collected (T X) θ (x X) t n : ℂ))
      ((t:ℂ)^X.card * panel T θ x t X)) :
    HasSum (fun n => (L n 0 0 (P n n 0 0) : ℂ)) (Translation.Reversal.evaluate (t:ℂ) (panel T θ x t) U) := by
  simp only [Translation.Reversal.evaluate,smul_eq_mul]
  refine (hasSum_sum hs).congr_fun fun n => ?_
  rw [← Complex.ofReal_sum,collect_all h hp he]

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
