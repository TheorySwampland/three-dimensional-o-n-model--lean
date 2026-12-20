module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.PhasePair

/-! A nonnegative continuous function of all projected spins preserves
the sign of the transverse two-point integral on a ferromagnetic torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open MeasureTheory StatisticalMechanics.PhaseDiagram Needle

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {T : Type}

theorem coord_re (i j : Fin N) (s : Spin N) : (coord i j s).re = s.val i := by
  simp [coord]

theorem re_joinSpin (h : i ≠ j) (x : Disc i j) (z : Circle) :
    (joinSpin h (x,z)).val i = discRadius x * XY.re z := by
  rw [← coord_re i j,coord_joinSpin,Complex.re_ofReal_mul]
  rfl

variable [AddCommGroup T] [Fintype T]

theorem transverse_nonneg (h : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T) (u v : T)
    (H : (T → Disc i j) → ℝ) (hH : Continuous H) (hpos : ∀ x, 0 ≤ H x) :
    0 ≤ ∫ η, (η u).val i * (η v).val i * H (fun t => spinProj i j (η t)) *
      torusWeight β π η ∂spinProduct N T := by
  have hcoord (t : T) : Continuous (fun η : T → Spin N => (η t).val i) :=
    (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply t))
  have hp : Continuous (fun η : T → Spin N => H (fun t => spinProj i j (η t))) :=
    hH.comp (continuous_pi fun t => (continuous_spinProj i j).comp (continuous_apply t))
  rw [integral_joined T h (F := fun η => (η u).val i * (η v).val i *
    H (fun t => spinProj i j (η t)) * torusWeight β π η)
    ((((hcoord u).mul (hcoord v)).mul hp).mul (continuous_torusWeight N β π))]
  apply integral_nonneg
  intro x
  have hr := mul_nonneg (mul_nonneg (discRadius_nonneg (x u)) (discRadius_nonneg (x v)))
    (mul_nonneg (hpos x) (Real.exp_pos (β * transverseEnergy π x)).le)
  have ha := integral_re_pair_nonneg (phaseEdge π) (phaseCoupling_nonneg hβ π x) u v
  refine (mul_nonneg hr ha).trans_eq ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [weight_joined,joined,re_joinSpin,spinProj_joinSpin]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
