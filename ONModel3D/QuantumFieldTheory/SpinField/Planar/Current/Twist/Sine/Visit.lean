module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four

/-! Global time of one physical field line. The field is allowed to
have arbitrarily small work at the chosen scale. The first entrance
estimate and the local fourth moment suffice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine

open Filter StatisticalMechanics NonGaussian Threshold
open PhaseDiagram.Threshold (Side)
open Current.Field (magnet magnet_pos work harmonic)
open IntegerCharge.Growth.History (State)

variable {ν : State} {δ A : ℝ}

theorem squareTime_of_separated (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j))
    (hs : Row.SingleRoot ν) (hf : Field.Four.Separated ν) :
    ∃ a : ℝ, 0 < a ∧ ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 < C ∧
      ∀ j : ℕ, ∀ h : ℝ, ∀ hh : 0 < h,
      b * Real.sqrt (boxDensity ν (2^j)) ≤ magnet h →
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^j)) →
      work (2^j) h ≤ 1 → ∀ᶠ L : Side in atTop, squareTime L hh.le ≤ C * harmonic h ^ 2 := by
  obtain ⟨n,a,ha,he⟩ := Visit.uniform_entry hν hs
  obtain ⟨e,he',hfour⟩ := Field.fourth_of_separated hν hδ hA hy hf
  refine ⟨min a e,lt_min ha he',fun b hb => ?_⟩
  obtain ⟨D,hD,ht⟩ := hfour b hb
  refine ⟨Visit.bound (Row.volume (n+1)) (Row.volume n) + D / 2,
    add_pos (Visit.bound_pos (Row.volume_pos _)) (half_pos hD),fun j h hh hm hu hw => ?_⟩
  have h₁ := he (2^j) (one_le_pow₀ one_le_two) h hh
    (hu.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Real.sqrt_nonneg _))) hw
  have h₂ := ht j h hh hm
    (hu.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.sqrt_nonneg _)))
  have hp := magnet_pos hh
  filter_upwards [h₁,h₂,Susceptibility.Kernel.tendsto_side.eventually
    (eventually_gt_atTop (2*2^j)),(Row.magnet_limit hh).eventually
      (gt_mem_nhds (show magnet h < 2 * magnet h by linarith))] with P hP hQ hsize hM
  exact Visit.physical hh (one_le_pow₀ one_le_two) hsize hM.le hw hP hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine
