module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Reflect
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Basic

/-! The mean of a word is real, by the reflection of one internal axis, item 7 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MeasureTheory
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {R : ℕ}

/-- The reflection of the internal axis `j`. -/
def turnOver (j : Fin N) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
  LinearIsometryEquiv.piLpCongrRight 2 fun k =>
    if k = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem coord_turnOver (hij : i ≠ j) (σ : SpinConfiguration N) (x : Site) :
    coord i j (Critical.rotate (turnOver j) σ x) = conj (coord i j (σ x)) := by
  have h1 : (Critical.rotate (turnOver j) σ x).val i = (σ x).val i := by
    change (if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
      ((σ x).val i) = _
    rw [ite_eq_right hij]
    rfl
  have h2 : (Critical.rotate (turnOver j) σ x).val j = -(σ x).val j := by
    change (if j = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
      ((σ x).val j) = _
    rw [ite_eq_left rfl]
    rfl
  simp only [coord,h1,h2,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

theorem signed_conj (s : Bool) (z : ℂ) : signed s (conj z) = conj (signed s z) := by
  cases s <;> simp [signed]

theorem value_turnOver (hij : i ≠ j) (W : List Atom) (σ : SpinConfiguration N) :
    value i j ν R W (Critical.rotate (turnOver j) σ) = conj (value i j ν R W σ) := by
  have h (a : Atom) : a.value i j ν R (Critical.rotate (turnOver j) σ) =
      conj (a.value i j ν R σ) := by
    cases a with
    | pole s x =>
      simp only [Atom.value,coord_turnOver hij,← map_pow,signed_conj,map_div₀,Complex.conj_ofReal]
    | wave s w =>
      have h1 : (w.sum fun x a => (a : ℂ) * conj (coord i j (σ x))) =
          conj (w.sum fun x a => (a : ℂ) * coord i j (σ x)) := by
        simp only [Finsupp.sum,map_sum,map_mul,Complex.conj_ofReal]
      simp only [Atom.value,coord_turnOver hij,h1,signed_conj,map_div₀,Complex.conj_ofReal]
  simp only [value,map_list_prod,List.map_map,Function.comp_def,h]

/-- The integral of a word is its mean. -/
theorem integral_value (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) (W : List Atom) :
    (∫ σ, value i j ν R W σ ∂ν.toMeasure) = (mean i j ν R W : ℂ) := by
  have h1 := Growth.integral_preserving ((Growth.reflected h).2.1 (turnOver j))
    (continuous_value i j ν R W)
  simp only [value_turnOver hij,integral_conj] at h1
  exact (Complex.conj_eq_iff_re.mp h1).symm

theorem integral_part (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) (W : List Atom) :
    (∫ σ, (value i j ν R W σ).re ∂ν.toMeasure) = mean i j ν R W ∧
      (∫ σ, (value i j ν R W σ).im ∂ν.toMeasure) = 0 := by
  have h1 := integral_value h hij R W
  constructor
  · exact integral_re (integrable_value i j ν R W)
  · have h2 := integral_im (integrable_value i j ν R W)
    rw [h1] at h2
    exact h2.trans (Complex.ofReal_im (mean i j ν R W))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
