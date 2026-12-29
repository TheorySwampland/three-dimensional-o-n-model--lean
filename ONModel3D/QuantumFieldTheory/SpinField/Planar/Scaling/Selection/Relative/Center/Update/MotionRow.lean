module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Homotopy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Average

/-! Match the coefficient path integral to the chosen quadrature exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Reference.Action Reference.Action.Series
open Letter Letter.Center

variable {ι : Type} [DecidableEq ι]
    {T : Series ι (regular hk) → (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    {h : Series ι (regular hk)}

/-- The response of a full interaction row to the block direction. -/
def drift (T : Series ι (regular hk) → (ι →₀ ℕ) → Module.End ℝ (regular hk))
    (h : Series ι (regular hk)) (L : Module.End ℝ (regular hk)) (t : ℝ) (d : ι →₀ ℕ) : regular hk :=
  ∑ a ∈ antidiagonal d, T (Center.scale t h) a.2 (L (Series.term a.1 h))

def pathUpdate (T : Series ι (regular hk) → (ι →₀ ℕ) → Module.End ℝ (regular hk))
    (h : Series ι (regular hk)) (L : Module.End ℝ (regular hk)) (t : ℝ) :=
  Series.ofFn fun d => ∑ a ∈ antidiagonal d, Center.primitive a.2.degree
    (fun s => T (Center.scale s h) a.2 (L (Series.term a.1 h))) t

theorem drift_origin (h₀ : Series.term 0 h = 0)
    (L : Module.End ℝ (regular hk)) (t : ℝ) : drift T h L t 0 = 0 := by
  simp [drift,h₀]

theorem path_origin (h₀ : Series.term 0 h = 0)
    (L : Module.End ℝ (regular hk)) (t : ℝ) :
    Series.term 0 (pathUpdate T h L t) = 0 := by
  rw [pathUpdate,term_ofFn]
  simp [Center.primitive,Quadrature.constant,h₀]

theorem path_begin (T : Series ι (regular hk) → (ι →₀ ℕ) → Module.End ℝ (regular hk))
    (h : Series ι (regular hk)) (L : Module.End ℝ (regular hk)) :
    pathUpdate T h L 0 = 0 := by
  apply Series.ext
  intro d
  simp only [pathUpdate,term_ofFn,primitive_zero,sum_const_zero,map_zero]

theorem path_end (T : Series ι (regular hk) → (ι →₀ ℕ) → Module.End ℝ (regular hk))
    (h : Series ι (regular hk)) (L : Module.End ℝ (regular hk)) :
    pathUpdate T h L 1 = lift (Center.average T h) (linear L h) := by
  apply Series.ext
  intro d
  simp only [pathUpdate,term_ofFn,primitive_at_one,lift_term]
  rw [Finsupp.sum_antidiagonal_swap d (fun j k =>
    Center.average T h j (Series.term k (linear L h)))]
  simp only [Center.average,Quadrature.integrate,term_linear,
    LinearMap.sum_apply,LinearMap.smul_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
