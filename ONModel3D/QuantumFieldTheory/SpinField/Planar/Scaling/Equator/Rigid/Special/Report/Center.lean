module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Triple

/-! Each admissible posterior score response has a single
integrable product representation, with its own centering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open Critical MeasureTheory Stress.Fixed.Construction.Posterior
open Stress.Shear.Net.Law (Table)

variable {I : Type} [Fintype I] {μ : FieldLaw 2}
    {T : Table I} {c B : ℝ} {n : ℕ}
    (y : I × Fin 2 → ℝ)

def centered (μ : FieldLaw 2) (T : Table I) (y : I × Fin 2 → ℝ)
    (i : I) (b : Axis) := dev μ T.S y (score T.S T.V y i b)

theorem score_integrable (h : T.Valid μ c B) (i : I) (b : Axis) :
    Integrable (fun ω => score T.S T.V y i b ω * likelihood T.S y ω) μ.toMeasure :=
  moment_integrable (fun u => (h.signal u).measurable)
    (score_bound h.rate h.bound h.signal h.velocity y i b 1)

theorem mixed_center (h : T.Valid μ c B) (hn : 2 ≤ n) (hu : n ≤ 3)
    (i : Fin n → I) (b : Fin n → Axis) :
    let f := ∏ j, centered μ T y (i j) (b j)
    Integrable (fun ω => f ω * likelihood T.S y ω) μ.toMeasure ∧
      posterior μ T.S y f = mixed μ T.S T.V y n i b := by
  have hs := fun u => (h.signal u).measurable
  have hp (i j : I) (a b : Axis) := moment_integrable hs (Bound.mul (d := 1)
    (score_bound h.rate h.bound h.signal h.velocity y i a 2)
    (score_bound h.rate h.bound h.signal h.velocity y j b 2) hs)
  have ht (i j k : I) (a b d : Axis) := moment_integrable hs (Bound.triple
    (score_bound h.rate h.bound h.signal h.velocity y i a 3)
    (score_bound h.rate h.bound h.signal h.velocity y j b 3)
    (score_bound h.rate h.bound h.signal h.velocity y k d 3) hs)
  interval_cases n
  · dsimp only
    rw [Fin.prod_univ_two]
    exact second hs (score_integrable y h _ _) (score_integrable y h _ _) (hp _ _ _ _)
  dsimp only
  rw [Fin.prod_univ_three]
  exact third hs (score_integrable y h _ _) (score_integrable y h _ _) (score_integrable y h _ _)
    (hp _ _ _ _) (hp _ _ _ _) (hp _ _ _ _) (ht _ _ _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
end
