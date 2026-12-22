module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! The mixed moment convergence uses a single filter for the four-point
function and each of the diagonal and off-diagonal two-point functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio

open Critical Filter MeasureTheory
open scoped Topology

variable {ι : Type} {l : Filter ι} {ρ : ι → FieldLaw 2} {μ : FieldLaw 2}

theorem tendsto_pair (hl : HasFieldLimit l ρ μ) (g h : SpinTest 2) :
    Tendsto (fun j => ∫ ω, ω g * ω h ∂(ρ j).toMeasure) l
      (𝓝 (∫ ω, ω g * ω h ∂μ.toMeasure)) := by
  simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    (hl.2 2 ![g,h]).2.2

theorem tendsto_fourthCumulant (hl : HasFieldLimit l ρ μ) (e : SpinSpace 2)
    (f : Fin 4 → RealTest) :
    Tendsto (fun j => fourthCumulant (ρ j) e f) l (𝓝 (fourthCumulant μ e f)) := by
  let g := fun i => directionalTest e (f i)
  have h (i k : Fin 4) := tendsto_pair hl (g i) (g k)
  exact ((hl.2 4 g).2.2).sub
    ((((h 0 1).mul (h 2 3)).add ((h 0 2).mul (h 1 3))).add ((h 0 3).mul (h 1 2)))

theorem tendsto_normProduct (hl : HasFieldLimit l ρ μ) (e : SpinSpace 2)
    (f : Fin 4 → RealTest) :
    Tendsto (fun j => normProduct (ρ j) e f) l (𝓝 (normProduct μ e f)) := by
  refine tendsto_finsetProd _ fun i _ => ?_
  simpa only [mixedMoment, Fin.prod_const] using
    (hl.2 2 (fun _ => directionalTest e (f i))).2.2.sqrt

theorem tendsto_deficit (hl : HasFieldLimit l ρ μ) {e : SpinSpace 2}
    {f : Fin 4 → RealTest} (h : 0 < normProduct μ e f) :
    Tendsto (fun j => deficit (ρ j) e f) l (𝓝 (deficit μ e f)) :=
  (tendsto_fourthCumulant hl e f).neg.div (tendsto_normProduct hl e f) h.ne'

/-- Rotation of the entire quartet, including all six ordered pairs.
The direction is fixed before taking the limit. -/
theorem fourthCumulant_eq_component {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2} {z : Spacing → Spacing}
    {a : ℕ → Spacing} (hs : IsSpinSymmetric ν)
    (hF : ∀ᶠ j in atTop, F (a j) = latticeField z (a j))
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (i : Fin 2) {e : SpinSpace 2} (he : ‖e‖ = 1) (f : Fin 4 → RealTest) :
    fourthCumulant μ e f = fourthCumulant μ (EuclideanSpace.single i (1 : ℝ)) f := by
  let v : SpinSpace 2 := EuclideanSpace.single i (1 : ℝ)
  have hm (n : ℕ) (u : Fin n → RealTest) :
      mixedMoment μ (fun k => directionalTest e (u k)) =
        mixedMoment μ (fun k => directionalTest v (u k)) :=
    limit_mixedMoment_eq_component hs hF hl i he (f := u) (fun _ _ => rfl)
  have hp (j k : Fin 4) :
      (∫ ω, ω (directionalTest e (f j)) * ω (directionalTest e (f k)) ∂μ.toMeasure) =
        ∫ ω, ω (directionalTest v (f j)) * ω (directionalTest v (f k)) ∂μ.toMeasure := by
    simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      hm 2 ![f j,f k]
  have h := hm 4 f
  unfold mixedMoment at h
  dsimp only [fourthCumulant, wickSum]
  rw [h]
  simp only [hp, v]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio
end
