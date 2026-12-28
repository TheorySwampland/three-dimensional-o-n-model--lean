module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Positive

/-!
# Folded domination implies domination of a transverse mirror norm
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


open QFTInfra.LatticeMaximalCorrelation (axisReflection)

def turn (s : ℕ) (X : Observable) : Observable := fun ω => X (ω ∘ axisReflection 2 (2*s))

theorem commute (s : ℕ) (x : Site) :
    axisReflection 2 (2*s) (M x) = M (axisReflection 2 (2*s) x) := by
  funext i
  simp only [axisReflection, Function.update_apply, M_apply]
  fin_cases i <;> simp

theorem turn_plus (s : ℕ) (i : Fin 2) (x : Site) :
    turn s (plus i x) = plus i (axisReflection 2 (2*s) x) := by
  funext ω
  simp [turn, plus, leg, commute]

theorem turn_minus (s : ℕ) (i : Fin 2) (x : Site) :
    turn s (minus i x) = minus i (axisReflection 2 (2*s) x) := by
  funext ω
  unfold minus
  split <;> simp [turn, leg, commute]

theorem Monomial.turn (h : Monomial X) (s : ℕ) : Monomial (Fold.turn s X) := by
  induction h with
  | one => exact .one
  | plus i x hx =>
    rw [turn_plus]
    exact .plus _ _ (by simpa [axisReflection] using hx)
  | minus i x hx =>
    rw [turn_minus]
    exact .minus _ _ (by simpa [axisReflection] using hx)
  | mul _ _ ih il => exact .mul ih il

theorem Positive.turn (h : Positive X) (s : ℕ) : Positive (Fold.turn s X) := by
  induction h with
  | basic h => exact .basic (h.turn s)
  | smul ha _ ih => exact .smul ha ih
  | add _ _ ih il => exact .add ih il

theorem Dominates.turn (h : Dominates Y X) (s : ℕ) :
    Dominates (Fold.turn s Y) (Fold.turn s X) :=
  ⟨h.add.turn s, h.sub.turn s⟩

theorem Dominates.continuous (h : Dominates Y X) : Continuous Y ∧ Continuous X := by
  have hy : (1/2:ℝ) • ((Y + X) + (Y - X)) = Y := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hx : (1/2:ℝ) • ((Y + X) - (Y - X)) = X := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact ⟨hy ▸ (continuous_const.smul (h.add.continuous.add h.sub.continuous) :
    Continuous ((1/2:ℝ) • ((Y + X) + (Y - X)))),
    hx ▸ (continuous_const.smul (h.add.continuous.sub h.sub.continuous) :
    Continuous ((1/2:ℝ) • ((Y + X) - (Y - X))))⟩

theorem Dominates.integral (h : Dominates Y X) (hν : IsFreeBoundaryState betaChi ν) :
    (∫ ω, X ω ∂ν.toMeasure) ≤ ∫ ω, Y ω ∂ν.toMeasure := by
  obtain ⟨hy,hx⟩ := h.continuous
  exact sub_nonneg.mp (by
    rw [← integral_sub (hy.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hx.integrable_of_hasCompactSupport (.of_compactSpace _))]
    exact h.sub.integral hν)

theorem Dominates.mirror_le (h : Dominates Y X) (hν : IsFreeBoundaryState betaChi ν) (s : ℕ) :
    mirror ν X s ≤ mirror ν Y s :=
  Real.sqrt_le_sqrt ((h.mul (h.turn s)).integral hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
