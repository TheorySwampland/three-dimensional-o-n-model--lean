module

public import ONModel3D.StatisticalMechanics.Lateral.Mirror
public import ONModel3D.StatisticalMechanics.LayerChain.Pair

/-! Two consecutive bond-plane reflections generate a two-step
translation, ising-ii/lateral.md, line 30. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open MeasureTheory LayerChain
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {N : ℕ+}

theorem mirror_shiftRead (k : Fin 3) {S : Finset Site} (hS : ∀ x ∈ S, x k = 0)
    (σ : SpinConfiguration N) (t : ℤ) :
    shiftRead S (Pi.single k t) (mirror k σ) = shiftRead S (Pi.single k (1-t)) σ := by
  funext x
  apply congrArg σ
  funext j
  by_cases hj : j = k
  · subst j
    simp [axisReflection, hS x.val x.property]
  · simp [axisReflection, hj]

private theorem shift_mirror_shift (k : Fin 3) (σ : SpinConfiguration N) :
    shift (Pi.single k 1) (mirror k (shift (Pi.single k 1) σ)) = mirror k σ := by
  funext x
  apply congrArg σ
  funext j
  by_cases hj : j = k
  · subst j
    simp [axisReflection]
    omega
  · simp [axisReflection, hj]

theorem two_step_of_reflected (k : Fin 3) {μ : ProbabilityMeasure (SpinConfiguration N)}
    (h₀ : reflected k μ = μ)
    (h₁ : reflected k (translate (Pi.single k 1) μ) = translate (Pi.single k 1) μ) :
    translate (Pi.single k 2) μ = μ := by
  have he : translate (Pi.single k 1) (reflected k (translate (Pi.single k 1) μ)) =
      reflected k μ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [translate, reflected, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (continuous_shift _).measurable (continuous_mirror k).measurable,
      Measure.map_map ((continuous_shift _).comp (continuous_mirror k)).measurable
        (continuous_shift _).measurable]
    exact congrArg (fun f => μ.toMeasure.map f) (funext (shift_mirror_shift k))
  rw [h₁, h₀, translate_add, ← Pi.single_add] at he
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
