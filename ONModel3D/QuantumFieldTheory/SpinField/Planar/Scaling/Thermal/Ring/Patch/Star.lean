module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Star.Concentration

/-! The finite two-star ratio converges to the reading on the graph
with separately wired endpoints. Both stars are sent to full strength
in the same limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch

open Filter MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian FixedCenter.Four
open Lattice.Certificate (score continuous_score)
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E]
  (g : Bridge.Graph V E) (A B : Finset V) (a b : V)

private theorem tilted (t : ℝ) (F : (V → Circle) → ℝ) :
    (∫ z, F z ∂(XY.product V).tilted (fun z => t * (score A a z + score B b z))) =
    (∫ z, (Lattice.Certificate.weight A a t z * Lattice.Certificate.weight B b t z) * F z
      ∂XY.product V) /
    (∫ z, Real.exp (t * (score A a z + score B b z)) ∂XY.product V) := by
  rw [integral_tilted, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [smul_eq_mul, div_mul_eq_mul_div, mul_add, Real.exp_add]
  rfl

private theorem ratio_tilted (t : ℝ) :
    let W := XY.angleWeight g.charge g.coupling 1
    let μ := (XY.product V).tilted (fun z => t * (score A a z + score B b z))
    ratio g A B a b t = (∫ z, XY.re (z a / z b) * W z ∂μ) / (∫ z, W z ∂μ) := by
  have hd : 0 < ∫ z, Real.exp (t * (score A a z + score B b z)) ∂XY.product V :=
    integral_exp_pos ((((continuous_score A a).add (continuous_score B b)).const_mul t).rexp
      |>.integrable_of_hasCompactSupport (.of_compactSpace _))
  dsimp only
  rw [ratio, Word.integral_law, Word.integral_law, XY.angleAverage, XY.angleAverage,
    div_div_div_cancel_right₀ (XY.partition_pos _ _ _).ne', tilted, tilted,
    div_div_div_cancel_right₀ hd.ne']
  simp only [mul_assoc, mul_left_comm (XY.re _)]

variable [DecidableEq V]

/-- Hard wiring as the common strong-field limit of finite stars. -/
theorem tendsto_star (ha : a ∈ A) (hb : b ∈ B) (hd : Disjoint A B) :
    Tendsto (ratio g A B a b) atTop (𝓝 (τ g A B)) := by
  let W := XY.angleWeight g.charge g.coupling 1
  have hW : Continuous W := XY.continuous_angleWeight _ _ _
  have hN : Continuous fun z : V → Circle => XY.re (z a / z b) * W z :=
    (XY.continuous_re.comp ((continuous_apply a).div' (continuous_apply b))).mul hW
  have hZ : 0 < ∫ θ, W (θ ∘ root A B) ∂XY.product (Option (Option V)) :=
    XY.partition_pos (identify g (root A B)).charge g.coupling 1
  have h := (star_integral A B a b ha hb hd hN).div
    (star_integral A B a b ha hb hd hW) hZ.ne'
  have he (θ : Option (Option V) → Circle) :
      (θ ∘ root A B) a / (θ ∘ root A B) b = θ none / θ (some none) := by
    have hba : b ∉ A := fun h => Finset.disjoint_left.mp hd h hb
    simp [root, ha, hb, hba]
  simp only [he] at h
  refine h.congr' (.of_forall fun t => ?_)
  exact (ratio_tilted g A B a b t).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch
