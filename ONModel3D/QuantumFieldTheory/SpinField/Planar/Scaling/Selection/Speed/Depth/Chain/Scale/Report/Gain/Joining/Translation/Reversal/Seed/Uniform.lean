module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Selected

/-! Positive orders and the unoccupied state share one geometric bound. The state at order zero retains its full graph price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

open Translation (Tilt Test)
open Translation.Vacuum (average)
open Translation.Attach (marked sheet)
open Reference (entries)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    (Z : Tilt A) (P : ∀ Y : Finset Site, (↥Y → A) → N W)
    (D₀ : Record F W η θ B Z.zone) (sites : W → Finset Site)
    (hs : Measurable sites) (T : Reading W) {t : ℝ}

open Real (exp)
variable {U : Finset Site} {C : ℝ} {w : W}

open Route.Trace (restrict_atoms site_grade atoms_zero atoms_empty)
variable {Z P D₀ sites} {δ K : ℝ}
    (d : D₀.Crops sites w) (h : Presented Z P D₀ sites U C w)
    (hs₀ : Measurable sites)
    (hd : D₀.closed)
    (ho : ∀ n, (D₀.operation n).Local (grade (fun x => (sites x).card)))
    (ht : Z.Disk δ K) (hz : |t| < δ) (hc : 0 ≤ C)

include d h hd ho ht hz hc in
theorem uniform_price
    (he : ∀ i, D₀.activation (atoms Z 1 U (spread Z P) t) sites hs₀ ∅ i =
      if i = 0 then vacuum η w else 0)
    (Y : Finset Site) (hy : Y ⊆ Z.zone) (i : ℕ) :
    ‖D₀.activation (atoms Z 1 U (spread Z P) t) sites hs₀ Y i‖ ≤
      exp η.val * (D₀.majorant (exp θ.val*seedCost C K)^2)^i := by
  have hp : 0 ≤ (D₀.majorant (exp θ.val*seedCost C K)^2)^i :=
    pow_nonneg (sq_nonneg _) _
  rcases eq_empty_or_nonempty Y with rfl | hY
  · rw [he]
    split
    · subst i
      rw [pow_zero,mul_one]
      exact vacuum_bound _ _
    rw [norm_zero]
    exact mul_nonneg (Real.exp_pos _).le hp
  by_cases hn : Y.card ≤ i
  · exact (selected_price d h hs₀ hd ht hz hc hy hn hY).trans
      (le_mul_of_one_le_left hp (Real.one_le_exp_iff.mpr η.nonneg))
  rw [active_zero h hs₀ ho (lt_of_not_ge hn),norm_zero]
  exact mul_nonneg (Real.exp_pos _).le hp

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
