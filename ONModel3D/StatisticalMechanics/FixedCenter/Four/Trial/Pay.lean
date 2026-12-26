module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Line

/-! Separate the two Young inequalities before integrating the centered error. -/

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

variable {i : Slot T R}

theorem pay (hV : V.Valid) (hD : D.Valid) (hE : V.Estimate D h K) (hi : V.plan.bit ω i = true)
    (z : Sample T C) :
    D.mag (V.place i) z * B.w ω (start i 0) z * V.gradient ω (start i 0) z +
      2 / V.price i * (B.line D ω i K z - B.error D ω i z) ≤
    4 / h * V.meanCost ω D i z + 16 * K / V.price i ^ 2 * V.jumpCost ω i z +
      1/4 * B.energyAt D ω (start i 0) z := by
  have hp := hV.positive i
  have hf : D.field (V.place i) = h := hE.field _
  by_cases hz : z ∈ V.stop ω i
  · have hy := mul_le_mul_of_nonneg_left
      (Visit.Valid.young hE.pos (V.center ω i z) (B.w ω (start i 0) z))
      (hD.mag_nonneg (V.place i) z)
    have hj : 2 / V.price i * (K / (V.price i / 8)) = 16 * K / V.price i ^ 2 := by
      field_simp
      ring
    have hk : 2 / V.price i * (V.price i / 8) = 1 / 4 := by field_simp; ring

    simp only [Test.first_gradient hV (show z ∈ V.pick ω i from ⟨hz,hi⟩),line,error,Test.meanCost,
      Test.jumpCost,Set.indicator_of_mem hz,energyAt,Data.cost,coord_start,hf]
    rw [mul_sub (2 / V.price i) (_ + _), mul_add (2 / V.price i),
      ← mul_assoc (2 / V.price i) (K / _),hj,← mul_assoc (2 / V.price i) (V.price i / 8),hk]
    linarith only [hy]
  · have hw := (B.adm ω).vanish (start i 0) z fun h => hz h.1
    simp [line,error,Test.meanCost,Test.jumpCost,hz,energyAt,Data.cost,hw]

end Field

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
