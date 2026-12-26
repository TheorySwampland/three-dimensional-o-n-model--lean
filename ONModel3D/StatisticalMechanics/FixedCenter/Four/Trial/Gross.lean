module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Field

/-! Only the values of the estimator already decided at each reading enter the averaged pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] [DecidableEq T] {R m : ℕ}

variable {V : Test T C R m} {ω : Tape T R} {z : Sample T C}

variable [DecidableEq C] {D : Data (Vertex T) C} {h K : ℝ} {d : Index T R m}

namespace Field

variable (B : Field V)

theorem gross_eq (hV : V.Valid) (hD : D.Valid) (d : Index T R m) :
    ∑ ω, pathMass V.plan.p ω * B.gross D ω d =
      ∑ ω, pathMass V.plan.p ω * B.current D ω d := by
  unfold gross current
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun ω _ =>
        (((hV.tame_guess ω).mul (B.tame_term ω d hD)).const_mul _).integrable hD,
      ← integral_finsetSum _ fun ω _ =>
        (((hV.tame_visible ω d).mul (B.tame_term ω d hD)).const_mul _).integrable hD]
  exact integral_congr_ae (.of_forall (B.sum_visible d hV D))

theorem pairing_eq (hV : V.Valid) (hD : D.Valid) :
    (∑ ω, pathMass V.plan.p ω * ∫ z, V.guess ω z *
      readings D (V.scheme ω) (B.w ω) (B.w' ω) z ∂D.law) =
    ∑ ω, pathMass V.plan.p ω * ∑ d, B.current D ω d := by
  have he (ω) : (∫ z, V.guess ω z * readings D (V.scheme ω) (B.w ω) (B.w' ω) z ∂D.law)
      = ∑ d, B.gross D ω d := by
    simp only [readings, Finset.mul_sum]
    exact integral_finsetSum _ fun d _ => ((hV.tame_guess ω).mul (B.tame_term ω d hD)).integrable hD
  simp only [he,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (γ := Tape T R)]
  exact Finset.sum_congr rfl fun d _ => B.gross_eq hV hD d

end Field

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
