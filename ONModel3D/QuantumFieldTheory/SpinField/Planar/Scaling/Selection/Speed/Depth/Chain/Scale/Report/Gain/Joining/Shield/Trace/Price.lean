module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Origin

/-! Uniform cost in every order for a tagged physical trial. Only the activated positions enter the coefficient estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route.Trace

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open scoped NNReal

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)


variable {X Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}

open Acceleration.Start.Local (budget)
variable (R : Decision I) {C : ℝ} {τ : ℝ≥0} (E : Z → I → Input G T u r b a₀ C τ t)
    (hC : 1 ≤ C) (hτ : 0 < τ)

open Scaling.Selection.Letter.Period.Magnetic (N)
open Activation.Record (atoms vacuum)
variable {J : Type} [MeasurableSpace J] [Fintype J] (Z₀ : Translation.Tilt J)
    (f : (↥Z₀.zone → J) → ℝ) (U : Finset Site)
    (ξ : Finset Site → (↥Z₀.zone → J) → N (State I Z G u r X)) (z : Z)
    (hξ : ∀ S ⊆ U, ∀ x, ∀ g : Table.Map (State I Z G u r X),
      (∀ w, tracked w = S → g w = 0) → N.eval _ (ξ S x) g = 0)
    (hv : ∑ x, f x • ξ ∅ x = vacuum θ (start I z G u r X))
    {D₀ : ℝ} (hD : 1 ≤ D₀)
    (hy : ∀ Y ⊆ X, Y.Nonempty → ∀ i, ‖atoms Z₀ f (U ∩ Y) ξ t i‖ ≤ D₀^(Y.card+i))

include hξ hv hD hy

theorem price (hYX : Y ⊆ X) (n : ℕ) :
    ‖(record (full A h hs hb hw R E hC hτ X)).activation (atoms Z₀ f U ξ t)
      tracked measurable_tracked Y n‖ ≤ Real.exp θ.val *
        ((record (full A h hs hb hw R E hC hτ X)).majorant D₀ ^ 2)^n := by
  let P := full A h hs hb hw R E hC hτ X
  have hp : 0 ≤ ((record P).majorant D₀ ^ 2)^n := pow_nonneg (sq_nonneg _) n
  rcases eq_empty_or_nonempty Y with rfl | hY
  · rw [first_activation A h hs hb hw R E hC hτ Z₀ f U ξ z hξ hv]
    split
    · subst n
      rw [pow_zero,mul_one]
      exact (Record.vacuum_bound _ _).trans (Real.exp_le_exp.mpr hw.le)
    rw [norm_zero]
    exact mul_nonneg (Real.exp_pos _).le hp
  by_cases hn : Y.card ≤ n
  · refine (fee_bound A h hs hb hw R E hC hτ hYX (restrict_atoms hξ) hD (hy Y hYX hY) hn).trans ?_
    exact le_mul_of_one_le_left hp (Real.one_le_exp_iff.mpr θ.nonneg)
  rw [(record P).activated_order _ _ measurable_tracked (local_tracked P _)
    (site_grade hξ) (lt_of_not_ge hn),norm_zero]
  exact mul_nonneg (Real.exp_pos _).le hp

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
