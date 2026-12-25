module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone.Positive
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Star
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Linear

/-! The table of two positive and two negative windows is the sum of the two
pairings minus eight times the deficit form, summable/average.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open MeasureTheory
open Duration (Window window windowed spread two)
open Fourth (green cross form)
open Fourth.Cone (leg four_same four_other four_pair two_eq two_zero green_average
  cross_average)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem window_field (i j : Fin N) (f : Window) (σ : SpinConfiguration N) :
    window i j f σ = (Fourth.field i f σ : ℂ) + Complex.I * (Fourth.field j f σ : ℂ) := by
  simp only [window, Fourth.field, Finsupp.sum, coord, Complex.ofReal_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

theorem two_green (hs : IsSpinSymmetric ν) (hij : i ≠ j) (f g : Window) :
    two i j ν f g = 2 * green i ν f g := by
  have h : two i j ν f g = Fourth.Cone.average ν (leg i f * leg i g + leg j f * leg j g) := by
    rw [Ratio.two_eq, Ratio.second, Ratio.re_integral (Ratio.continuous_second i j f g)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp [window_field, Complex.mul_re]
  rw [h, map_add, two_eq hs hij, ← green_average]
  ring

theorem continuous_four (f g h k : Window) :
    Continuous (spread (N := N) i j {f, g} {h, k}) := by
  have hc := fun w => Ratio.continuous_window (N := N) i j w
  have he : spread (N := N) i j {f, g} {h, k} = fun σ => window i j f σ * window i j g σ *
      ((starRingEnd ℂ) (window i j h σ) * (starRingEnd ℂ) (window i j k σ)) := by
    funext σ
    simp [spread]
  rw [he]
  exact ((hc f).mul (hc g)).mul ((Complex.continuous_conj.comp (hc h)).mul
    (Complex.continuous_conj.comp (hc k)))

/-- The two pairings and the deficit. -/
theorem quad (hs : IsSpinSymmetric ν) (hij : i ≠ j) (f g h k : Window) :
    windowed i j ν {f, g} {h, k} = two i j ν f h * two i j ν g k + two i j ν f k * two i j ν g h -
      8 * form i j ν f g h k := by
  have h0 : windowed i j ν {f, g} {h, k} = Fourth.Cone.average ν (
      (leg i f * leg i g * (leg i h * leg i k) + leg j f * leg j g * (leg j h * leg j k)) -
      (leg i f * leg i g * (leg j h * leg j k) + leg i h * leg i k * (leg j f * leg j g)) +
      ((leg i f * leg i h * (leg j g * leg j k) + leg i f * leg i k * (leg j g * leg j h)) +
        (leg i g * leg i h * (leg j f * leg j k) + leg i g * leg i k * (leg j f * leg j h)))) := by
    rw [windowed, Ratio.re_integral (continuous_four f g h k)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp [spread, window_field, Complex.mul_re, Complex.mul_im]
    ring
  rw [h0]
  simp only [map_add, map_sub]
  rw [four_other hs hij, four_same hs hij, four_pair hs hij h k f g, four_pair hs hij g h f k,
    four_pair hs hij g k f h]
  simp only [two_green hs hij, form, cross_average]
  ring

/-- The defect of a source is a multiple of the deficit form. -/
theorem defect_form (hs : IsSpinSymmetric ν) (hij : i ≠ j) (p f g : Window) :
    Ratio.defect i j ν p f g = 4 * form i j ν p p f g := by
  rw [Ratio.defect, quad hs hij]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
