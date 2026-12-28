module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.First
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The first harmonic, the critical twist and the growth of the
two magnetic units are all evaluated in the same free state. Only
the centred wired second harmonic enters the remaining bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial.Relay (SecondRate)
open Equator.Window.Ramp.Budget.Trial.Wired (first_of_twist)
open Thermal.Exclusion.Wall.Prediction (pin)
open NonGaussian (betaChi)

variable {ν : State} {α C H : ℝ}

theorem prediction_of_second (a : Growth ν α C) (hH : 0 < H)
    (h₂ : ∀ l d : ℕ, 1 ≤ l → l ≤ d → SecondRate ν 0 l d H) :
    ∃ M : ℝ, 0 < M ∧ Uniform ν α M := by
  have ht := Current.bounded_twist
  obtain ⟨K,hK,h₁⟩ := first_of_twist a ht
  obtain ⟨D,hD,hp⟩ := pin ht
  obtain ⟨B,hB,hc⟩ := center_upper a hD hp
  obtain ⟨U,_,hu⟩ := continuous_bound a (zero_le_one.trans hK) hH.le hB.le (h₁ 0) h₂ hc
  obtain ⟨N,hN,hn⟩ := local_bound a ht hD hp hu
  exact uniform a hD hp hN hn

theorem of_second (hν : IsFreeBoundaryState betaChi ν) (hH : 0 < H)
    (h₂ : ∀ l d : ℕ, 1 ≤ l → l ≤ d → SecondRate ν 0 l d H) :
    ∃ D κ : ℝ, 1 ≤ D ∧ 0 < κ ∧ Bound ν D κ := by
  obtain ⟨α,C,a⟩ := growth_of_contact hν Current.bounded_twist (Current.Twist.contact_bounds hν)
  obtain ⟨M,hM,hm⟩ := prediction_of_second a hH h₂
  obtain ⟨D,hD,hd⟩ := of_uniform a Current.bounded_twist hM hm
  exact ⟨D,α,hD,a.pos,hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
