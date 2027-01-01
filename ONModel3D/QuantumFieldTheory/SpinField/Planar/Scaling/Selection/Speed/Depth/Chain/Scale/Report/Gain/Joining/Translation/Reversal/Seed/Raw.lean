module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Vacuum

/-! Keep the unscaled vacuum. Identify the actual partition and marked numerator before any common normalization. -/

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

def raw (U : Finset Site) (t : ℝ) :=
  D₀.readPanel (atoms Z 1 U (spread Z P) t) sites hs T t

variable [MeasurableSingletonClass A]

theorem raw_partition (hr : ∀ i u, (Z.u i u t).im = 0)
    (hp : ∀ Y ⊆ Z.zone, ∀ p, N.eval W (P Y p) (T θ 0) = marginal Z (entries Z.base Z.zone) Y p)
    (h : D₀.Account (atoms Z 1 Z.zone (spread Z P) t) sites hs T t) :
    Z.partition t = Translation.Reversal.evaluate (t:ℂ) (raw Z P D₀ sites hs T Z.zone t) Z.zone := by
  refine partition Z D₀ sites hs T _ ?_
  have h₁ : (fun _ : ↥Z.zone → A => ((1:ℝ):ℂ)) = 1 := by simp; rfl
  have he := marginal_expansion Z P (entries Z.base Z.zone) D₀ sites hs T
    (Subset.rfl) hr hp h
  rw [value_entries,show (fun w => ((1 : (↥Z.zone → A) → ℝ) w : ℂ)) = 1 from h₁] at he
  exact he

def markedLaw (f : Translation.Test A) (w : ↥Z.zone → A) :=
  entries Z.base Z.zone w * f (Translation.complete Z.zone w)

omit [MeasurableSingletonClass A] in
theorem marked_value (f : Translation.Test A) (t : ℝ) :
    valueAt Z 1 Z.zone (markedLaw Z f) t =
      average Z (marked Z f * sheet Z t Z.zone) := by
  refine sum_congr rfl fun w _ => ?_
  simp only [markedLaw,Pi.one_apply,Pi.mul_apply,marked,Complex.ofReal_mul,
    Complex.ofReal_one,one_mul,mul_assoc]

omit [MeasurableSingletonClass A] in
theorem raw_numerator (f : Translation.Test A) (hr : ∀ i u, (Z.u i u t).im = 0)
    (hp : ∀ Y ⊆ Z.zone, ∀ p, N.eval W (P Y p) (T θ 0) = marginal Z (markedLaw Z f) Y p)
    (h : D₀.Account (atoms Z 1 Z.zone (spread Z P) t) sites hs T t) :
    average Z (marked Z f * sheet Z t Z.zone) =
      Translation.Reversal.evaluate (t:ℂ) (raw Z P D₀ sites hs T Z.zone t) Z.zone := by
  rw [← marked_value]
  exact (marginal_expansion Z P _ D₀ sites hs T Subset.rfl hr hp h).apply

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
