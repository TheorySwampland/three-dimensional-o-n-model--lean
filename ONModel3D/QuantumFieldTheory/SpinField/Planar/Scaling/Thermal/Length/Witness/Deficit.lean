module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Small
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Comparison

/-! Every high peak already has its own axial lower bound and
fourth-moment deficit. These conclusions need no information from
the wired ends or from two-arm separation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter NonGaussian.Budget StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Packing (density_pos quotient_pos)

variable {β D : ℝ} {i L : ℕ} {P : FieldLaw 2}

theorem Weak.Peak.regular (h : Weak.Peak β i) (hb : β ∈ Set.Ioc 0 betaChi) :
    NonGaussian.Charge.Regular (X β) 1 2 (2^i) := by
  suffices NonGaussian.Charge.Regular (X β) 1 ((2:ℝ)^((0:ℝ)+1)) (2^i) by simpa
  refine NonGaussian.Qualification.regular_of_log (positive hb) (mono hb) zero_le_one ?_
  intro j hj
  have hu := Real.logb_le_logb_of_le one_lt_two (quotient_pos hb j) (h j hj)
  unfold Weak.quotient at hu
  rw [Real.logb_div (positive hb _).ne' (by positivity),
    Real.logb_div (positive hb _).ne' (by positivity),
    Nat.cast_pow,Nat.cast_two,Nat.cast_pow,Nat.cast_two,logb_two_pow,logb_two_pow] at hu
  unfold dyadicLog
  linarith only [hu]

theorem Weak.Peak.density :
    ∃ c > (0:ℝ), ∀ᶠ i in atTop, ∀ β ∈ Set.Ioc 0 betaChi, Weak.Peak β i →
      c * Packing.density β i ≤ g β i := by
  obtain ⟨n,c,_,hc,he⟩ := Record.Axis.restricted_lower (p := 1) le_rfl
    (show (0:ℝ) < 2 by norm_num)
  refine ⟨c,hc,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).eventually_ge_atTop n]
    with i hi β hb h
  exact he (free_regular hb) hi (h.regular hb)

theorem Weak.Peak.gap (ht : Current.BoundedTwist) :
    ∃ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ β : Band, Weak.Peak β i →
      ε ≤ NonGaussian.Charge.gap (XY.freeState β) (2^i) := by
  obtain ⟨c,hc,he⟩ := Weak.Peak.density
  obtain ⟨ε,hε,hu⟩ := gap_of_axial ht hc
  refine ⟨ε,hε,?_⟩
  filter_upwards [he,(tendsto_pow_atTop_atTop_of_one_lt
    (by decide : (1:ℕ)<2)).eventually_ge_atTop 64] with i hi hr β hp
  exact hu β _ hr (hi β (in_band β.property) hp)

theorem Witness.Sequence.deficit (s : Witness.Sequence D L P) (ht : Current.BoundedTwist) :
    NonGaussian.fourthCumulant P first (fun _ => plateau) < 0 := by
  obtain ⟨ε,hε,h⟩ := Weak.Peak.gap ht
  refine neg_pos.mp (lt_of_lt_of_le (show (0:ℝ) < 3*ε/4 by positivity)
    (ge_of_tendsto (NonGaussian.Ratio.tendsto_fourthCumulant s.law first
      (fun _ => plateau)).neg ?_))
  filter_upwards [s.radius.eventually h] with n hn
  linarith only [hn (s.b n) (s.peaks n).1,gap_le (s.b n) (s.u n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
