module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Pullback

/-! Uniformly bounded exterior readings with pointwise vanishing on fixed graphs have vanishing averages against every prescribed word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow
open Acceleration.Support (Fiber)
open Acceleration.Start (Source drop includeCell drop_include)
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

namespace Far

variable {κ V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Frame κ} {u r : ℝ} {θ a : Wide} {R X : Finset Site}
    (S : Source G u r θ V)
    (U : Site → A → Acceleration.Support.Space G (r/2) r {0})
    (p : ↥R → A) (ha : a.val < θ.val)


theorem vanishes {Ω : Type} [MeasurableSpace Ω] (μ : N Ω) {K : ℝ}
    {f : ℕ → Table.Map Ω} (hK : 0 ≤ K) (hf : ∀ᶠ n in atTop, ‖f n‖ ≤ K)
    (ht : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 0)) :
    Tendsto (fun n => N.eval _ μ (f n)) atTop (𝓝 0) := by
  let v : ℕ → Table.Map Ω := fun n => if ‖f n‖ ≤ K then f n else 0
  have he : v =ᶠ[atTop] f := hf.mono fun n h => ite_eq_left h
  have hb (n) : ‖v n‖ ≤ K := by
    unfold v
    split
    · assumption
    · rw [norm_zero]; exact hK
  have hh : ∀ w, Tendsto (fun n => v n w) atTop (𝓝 ((0 : Table.Map Ω) w)) := by
    intro w
    exact (ht w).congr' (he.symm.mono fun _ h => congrArg (fun g : Table.Map Ω => g w) h)
  have hh' := N.bounded_convergence μ hb hh
  rw [map_zero] at hh'
  exact hh'.congr' (he.mono fun _ h => congrArg (N.eval _ μ) h)

theorem letters_limit {X : ℕ → Finset Site} {f : ∀ n, Table.Map (Fiber G u r (X n))}
    {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ᶠ n in atTop, ∀ h : R ⊆ X n, ∀ w, ‖f n (place S h w)‖ ≤ K)
    (ht : ∀ w, Tendsto (fun n => narrow S R (f n) w) atTop (𝓝 0)) :
    Tendsto (fun n => N.eval _ (letters S U p ha) (narrow S R (f n))) atTop (𝓝 0) := by
  refine vanishes _ hK ?_ ht
  filter_upwards [hf] with n hn
  by_cases h : R ⊆ X n
  · refine (Table.norm_le hK).mpr fun w => ?_
    rw [narrow_apply S (f n) h]
    exact hn h w
  rw [narrow,dite_eq_right h,norm_zero]
  exact hK

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
