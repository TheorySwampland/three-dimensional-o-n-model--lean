module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Atoms

/-! A graph with support Y reads the marginal on Y. Extend each assignment once into the full trial to avoid charging an arbitrary number of absent letters. -/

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

variable [Nonempty A] {Y : Finset Site}
    (P : ∀ Y : Finset Site, (↥Y → A) → N W) (law : (↥Z.zone → A) → ℝ)

def forgetWord (Y : Finset Site) (w : ↥Z.zone → A) :=
  Y.restrict (Translation.complete Z.zone w)

def fillWord (Y : Finset Site) (p : ↥Y → A) :=
  Z.zone.restrict (Translation.complete Y p)

def marginal (Y : Finset Site) (p : ↥Y → A) :=
  ∑ w, if forgetWord Z Y w = p then law w else 0

def spread (Y : Finset Site) (w : ↥Z.zone → A) :=
  ∑ p, if fillWord Z Y p = w then P Y p else 0

omit [Fintype A] in
theorem local_direction (hY : Y ⊆ Z.zone) (w : ↥Z.zone → A) (i : Site) (hi : i ∈ Y) :
    direction Z t i (fillWord Z Y (forgetWord Z Y w)) = direction Z t i w := by
  simp only [direction,Translation.Vacuum.initial,dite_eq_left (hY hi)]
  have h : fillWord Z Y (forgetWord Z Y w) ⟨i,hY hi⟩ = w ⟨i,hY hi⟩ := by
    change Translation.complete Y (forgetWord Z Y w) i = _
    rw [Translation.complete,dite_eq_left hi]
    change Translation.complete Z.zone w i = _
    rw [Translation.complete,dite_eq_left (hY hi)]
  rw [h]

theorem spread_sum (Y : Finset Site) (c : (↥Z.zone → A) → ℝ) :
    ∑ w, c w • spread Z P Y w = ∑ p, c (fillWord Z Y p) • P Y p := by
  simp only [spread,smul_sum,smul_ite,smul_zero]
  rw [sum_comm]
  simp

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
