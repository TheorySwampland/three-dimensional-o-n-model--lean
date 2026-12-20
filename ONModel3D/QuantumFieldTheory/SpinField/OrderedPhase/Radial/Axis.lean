module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.SquareZero
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.BlockLimit

/-! Eliminate the axial variance for the one- and two-dimensional projected
blocks of continuity/small.md. The field is only used to select the
finite-volume approximation of the given state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Radial

open Longitudinal PolynomialField

variable {N : ℕ+} {β k c d : ℝ} {x y z : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)}

theorem Split.zero_one (D : Split {x} x y) (hν : Face.IsMaximal β x ν)
    (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hxy : x ≠ y) : LongitudinalZero ν (axisSpin x) := by
  have he := maximal_axis_ergodic hν hβ
  obtain ⟨U, _, _, hw, _⟩ := exists_polynomial_wave_of_two_le hN hβ he
  have hq := D.pairing_one hν hN hβ hm hw hxy
  have ha : ({x} : Finset (Fin N))ᶜ.Nonempty := ⟨y, by simp [hxy.symm]⟩
  have hp := (D.comparisons hν hβ).products hN hβ hν hw (Finset.singleton_nonempty x) ha hq
  exact longitudinal_zero_one hN hβ hν hm (D.spin_nonneg hν hβ) hp

theorem Split.zero_two (D : Split {x,z} x y) (hν : Face.IsMaximal β x ν)
    (hN : 3 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    LongitudinalZero ν (axisSpin x) := by
  have h₂ : 2 ≤ N.val := by omega
  have he := maximal_axis_ergodic hν hβ
  obtain ⟨U, _, _, hw, _⟩ := exists_polynomial_wave_of_two_le h₂ hβ he
  have hq := D.pairing_two hν hN hβ hm hw hxy hxz hyz
  have ha : ({x,z} : Finset (Fin N))ᶜ.Nonempty := ⟨y, by simp [hxy.symm,hyz]⟩
  have hp := (D.comparisons hν hβ).products h₂ hβ hν hw ⟨x,by simp⟩ ha hq
  exact longitudinal_zero_two h₂ hβ hν hm hxz (D.spin_nonneg hν hβ) hp

theorem axis_zero (hN : 2 ≤ N.val) (hN' : N.val ≤ 4) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β)
    (hν : Face.IsMaximal β (⟨0,N.property⟩ : Fin N) ν) :
    LongitudinalZero ν (axisSpin (⟨0,N.property⟩ : Fin N)) := by
  rcases (show N.val = 2 ∨ N.val = 3 ∨ N.val = 4 by omega) with h | h | h
  · have hu : N = 2 := PNat.eq h
    subst N
    exact splitTwo.zero_one hν hN hβ hm (by decide)
  · have hu : N = 3 := PNat.eq h
    subst N
    exact splitThree.zero_one hν hN hβ hm (by decide)
  · have hu : N = 4 := PNat.eq h
    subst N
    exact splitFour.zero_two hν (by decide) hβ hm (by decide) (by decide) (by decide)

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
