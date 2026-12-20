module

public import ONModel3D.StatisticalMechanics.CenterPlane.Known
public import ONModel3D.StatisticalMechanics.CenterPlane.Triangle

/-! The common axis and the two sides of a known band in
center-plane/diamond.md, lines 59–81. A reflection parallel to a
normal bond carries the entire reading to the reflected site. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {N : ℕ+} {β : ℝ} {k l : Fin 3} {x : Site} {r : ℕ}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem known_intersection (hkl : k ≠ l) (c : Comparison β l μ ν)
    (hx : x ∈ plane l) : Known β k μ ν x := by
  have hy : x + Pi.single k 1 ∈ plane l := by
    change x l = 0 at hx
    simp [plane, hkl.symm, hx]
  intro u
  apply c.same
  intro σ τ he
  rw [normalWeight_apply, normalWeight_apply, he _ hx, he _ hy]

private theorem integral_normal_reflect (hkl : k ≠ l) (hr : Reflects l μ)
    (β : ℝ) (x : Site) (u : Rot N) :
    (∫ σ, normalWeight β k (axisReflection l 0 x) u σ ∂μ.toMeasure) =
      ∫ σ, normalWeight β k x u σ ∂μ.toMeasure := by
  have he : axisReflection l 0 (x + Pi.single k 1) = axisReflection l 0 x + Pi.single k 1 := by
    funext d
    by_cases hd : d = l
    · simp [axisReflection, hd, hkl.symm]
    · simp [axisReflection, hd]
  have hp : MeasurePreserving (flip l) μ.toMeasure μ.toMeasure := hr
  have hi := integral_map hp.aemeasurable (normalWeight β k x u).continuous.aestronglyMeasurable
  rw [hp.map_eq] at hi
  simpa only [normalWeight_apply, flip, Function.comp_apply, he] using hi.symm

theorem known_reflect (hkl : k ≠ l) (c : Comparison β l μ ν)
    (hh : Known β k μ ν (axisReflection l 0 x)) : Known β k μ ν x := by
  intro u
  exact (integral_normal_reflect hkl c.mirror β x u).symm.trans
    ((hh u).trans (integral_normal_reflect hkl c.reflects β x u))

theorem exists_vertex (hkl : k ≠ l) (hx : x ∈ plane k) (hl : x l = (r : ℤ)) :
    ∃ a : Site, a k = 0 ∧ a l = 0 ∧ vertex k l a r 0 = x := by
  refine ⟨x - Pi.single l (r : ℤ), ?_, ?_, ?_⟩
  · simp [hkl, show x k = 0 from hx]
  · simp [hl]
  · rw [vertex_zero, sub_add_cancel]

theorem exists_vertex_reflect (hkl : k ≠ l) (hx : x ∈ plane k) (hl : x l = -(r : ℤ)) :
    ∃ a : Site, a k = 0 ∧ a l = 0 ∧ vertex k l a r 0 = axisReflection l 0 x := by
  apply exists_vertex hkl
  · simp [plane, axisReflection, hkl, show x k = 0 from hx]
  · simp [axisReflection, hl]

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
