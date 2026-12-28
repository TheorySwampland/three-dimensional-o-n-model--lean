module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Point

/-! Record-scale estimates suffice throughout the thermal prefix.
A single ordinary charge record closes the split estimate. The
remaining continuum test concerns a returning thermal law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical
open FirstZero.Orbit (Cycle)
open Collision (DoubleCollision)
open Newton.Contact (Roots)

variable {D c K R H M : ℝ} {L W : ℕ}

theorem Split.AtRecord.meeting (hs : Split.AtRecord D Ratio.Mark.slope)
    (ht : Current.BoundedTwist) (hd : Density D c) (hc : 0 < c)
    (hL : 4 ≤ L) (hK : 0 ≤ K) (hr : Roots D K L) : Nonempty (Meeting D) :=
  (hs.full ht hd hc hL hK hr).meeting_of_density ht hd hc hL hK hr

theorem Newton.Contact.Roots.meeting (hr : Roots D K L)
    (ht : Current.BoundedTwist) (hd : Density D c) (hc : 0 < c)
    (hL : 4 ≤ L) (hK : 0 ≤ K) : Nonempty (Meeting D) :=
  (Split.atRecord hc hd).meeting ht hd hc hL hK hr

theorem Newton.Contact.Roots.three_halves (hr : Roots D K L)
    (ht : Current.BoundedTwist) (hd : Density D c) (hc : 0 < c)
    (hL : 4 ≤ L) (hK : 0 ≤ K) : ∃ A, Lower D (3/2) A := by
  obtain ⟨h⟩ := hr.meeting ht hd hc hL hK
  obtain ⟨_,_,hcomp⟩ := h.comparison hc hd
  exact h.three_halves hc hd hcomp

theorem Meeting.growth_of_double (h : Meeting 1) (ht : Current.BoundedTwist)
    (hw : Wire.Input)
    (hs : ∀ P : FieldLaw 2, Return.Origin 1 P →
      NonGaussian.fourthCumulant P first (fun _ => plateau) < 0 →
      ∀ q : Cycle, Return.Returns P q → DoubleCollision P) :
    ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), Reheat.Growth η c C :=
  h.growth ht hw (noPlateau_of_double hw h (hw.windowGap ht) hs)

theorem growth_of_records (ht : Current.BoundedTwist) (hw : Weak.PeakTests H M W)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hr : Source.Tests 1 K R L) (hL : 4 ≤ L)
    (hp : ∀ P : FieldLaw 2, Return.Origin 1 P →
      NonGaussian.fourthCumulant P first (fun _ => plateau) < 0 →
      ∀ q : Cycle, Return.Returns P q → DoubleCollision P) :
    ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), Reheat.Growth η c C := by
  obtain ⟨hi⟩ := hw.input hH hM ht
  obtain ⟨c,hc,hd⟩ := hi.density 1
  obtain ⟨U,hU,hu⟩ := hr.roots hL
  obtain ⟨h⟩ := hu.meeting ht hd hc hL hU.le
  exact h.growth_of_double ht hi hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
