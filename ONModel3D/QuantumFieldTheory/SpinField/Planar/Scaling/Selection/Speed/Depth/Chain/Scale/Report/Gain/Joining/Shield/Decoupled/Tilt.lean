module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Unmarked

/-! Sum the original finite tilt by the number of chosen price factors. No division by the real parameter is used at degree zero. -/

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

open Translation (Tilt)
open Translation.Vacuum (average initial)
open Translation.Attach (sheet)

variable {A : Type} [MeasurableSpace A] [Fintype A] (Z : Tilt A)
    (a : (↥Z.zone → A) → ℂ)

def atSource (t : ℝ) (n : ℕ) :=
  ∑ Y ∈ Z.zone.powersetCard n, Translation.Vacuum.average Z (a * ∏ i ∈ Y, Translation.Vacuum.initial Z t i)

theorem source_sum (t : ℝ) :
    HasSum (atSource Z a t) (Translation.Vacuum.average Z (a * sheet Z t Z.zone)) := by
  rw [sheet,prod_one_add,mul_sum,map_sum]
  refine (hasSum_sum (s := Z.zone.powerset) (fun Y _ => hasSum_ite_eq' Y.card
    (Translation.Vacuum.average Z (a * ∏ i ∈ Y, Translation.Vacuum.initial Z t i)))).congr_fun fun n => ?_
  rw [atSource,powersetCard_eq_filter,sum_filter]

theorem expansion
    (h : ∀ n, (R n).Paired n (L n))
    (hp : ∀ n l, l ≤ n → Precision.Shuffle.follows n (R n) (P n l))
    (he : ∀ n a, a ≤ n → (∑ X ∈ Z.zone.powerset, t^a*N.eval _ (x X a) (T X θ (n-a))) =
      weightedRead (L n) (P n) t a (n-a))
    (hs : ∀ X ∈ Z.zone.powerset, HasSum (fun n => (collected (T X) θ (x X) t n : ℂ))
      ((t:ℂ)^X.card * panel T θ x t X))
    (hi : ∀ n, (L n 0 0 (P n n 0 0) : ℂ) = atSource Z a t n) :
    Expansion T θ x Z.zone R L P t (Translation.Vacuum.average Z (a * sheet Z t Z.zone)) :=
  ⟨h,hp,hs,he,(source_sum Z a t).congr_fun fun n => hi n⟩

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
