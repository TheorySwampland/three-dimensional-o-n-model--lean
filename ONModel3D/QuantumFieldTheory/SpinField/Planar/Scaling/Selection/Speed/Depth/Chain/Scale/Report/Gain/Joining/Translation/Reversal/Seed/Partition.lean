module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.External
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Panel

/-! Use the actual marked partition functions and the real finite chart, with no division by the trial parameter at zero. -/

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
open Translation.Vacuum (average initial)
open Translation.Attach (marked sheet)
open Reference (entries)
open Metric
variable {A : Type} [MeasurableSpace A] [Fintype A] (Z : Tilt A)
    (f : (↥Z.zone → A) → ℝ) {K δ t : ℝ}

variable [Nonempty A] [MeasurableSingletonClass A]
    (D₀ : Record F W η θ B Z.zone) (sites : W → Finset Site)
    (hs : Measurable sites) (T : Reading W) (x : ℕ → N W)

theorem partition
    (h : D₀.Restored x sites hs T t (average Z (1 * sheet Z t Z.zone))) :
    Z.partition t = Translation.Reversal.evaluate (t:ℂ) (D₀.readPanel x sites hs T t) Z.zone := by
  rw [readPanel,Translation.Vacuum.start,Translation.Vacuum.single_eq,← h.apply,one_mul,sheet]

theorem partition_of_atoms (ξ : Finset Site → (↥Z.zone → A) → N W)
    (hr : ∀ i u, (Z.u i u t).im = 0)
    (he : ∀ Y ⊆ Z.zone, ∀ w, N.eval W (ξ Y w) (T θ 0) = entries Z.base Z.zone w)
    (h : D₀.Account (atoms Z 1 Z.zone ξ t) sites hs T t) :
    Z.partition t = Translation.Reversal.evaluate (t:ℂ)
      (D₀.readPanel (atoms Z 1 Z.zone ξ t) sites hs T t) Z.zone := by
  exact partition Z D₀ sites hs T _ (by
    simpa only [Pi.one_apply,Complex.ofReal_one,show (fun _ : ↥Z.zone → A => (1:ℂ)) = 1 from rfl]
      using external_entries Z 1 Z.zone ξ D₀ sites hs T hr he h)

omit [Nonempty A] [MeasurableSingletonClass A] [Fintype A] in
theorem empty_table {w : W}
    (h₀ : D₀.activation x sites hs ∅ 0 = vacuum η w)
    (h₁ : ∀ k, D₀.activation x sites hs ∅ (k+1) = 0)
    (hv : ∀ j, N.eval W (vacuum η w) (T η j) = if j = 0 then 1 else 0) :
    ∀ i j : ℕ, N.eval W (D₀.activation x sites hs ∅ i) (T η j) =
      if i = 0 ∧ j = 0 then 1 else 0 := by
  rintro (_ | i) j
  · simpa only [h₀,true_and] using hv j
  simp [h₁]

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
