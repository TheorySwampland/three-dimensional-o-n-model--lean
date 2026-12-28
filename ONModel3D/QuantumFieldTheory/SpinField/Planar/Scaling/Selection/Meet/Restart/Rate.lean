module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Simultaneous comparison rates for the designated critical free
state, with a single bound for the two angular harmonics. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged

open NonGaussian Qualification Equator.Window.Ramp Budget.Trial Budget.Plan.Scale

theorem rate {ν : State} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ K A B α C : ℝ, Recovery.Layer.Match.Rates ν K A B ∧ Growth ν α C := by
  obtain ⟨α,C,hg⟩ := growth_of_contact hν Current.bounded_twist (Current.Twist.contact_bounds hν)
  obtain ⟨K,H,hK,hH,h₁,h₂⟩ := Wired.rates_of_growth hg
  obtain ⟨A,B,he⟩ := Smoothing.Mirror.estimates hg Current.bounded_twist
    hK hH.le h₁ h₂ 2 even_two (by decide)
  refine ⟨max K H,A,B,α,C,⟨hK.trans (le_max_left _ _),?_,?_,he⟩,hg⟩
  · intro o l d hl hd
    exact (h₁ o l d hl hd).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (leg_pos hν d).le) (leg_pos hν l).le)
  intro o l d hl hd
  exact (h₂ o l d hl hd).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (div_nonneg (amplitude_pos hν d).le (amplitude_pos hν l).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged
