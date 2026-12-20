module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Integration
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Oblique

/-! The rank-one and rank-two projections of continuity/small.md, lines 25–39,
and embedding/association/harmonic.md, lines 27–31. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Critical.Activation (quotient)
open Longitudinal (axisValue oblique oblique_first oblique_other)

variable {N : ℕ+} {x y z : Fin N} {A : Finset (Fin N)}
    {ν : ProbabilityMeasure (SpinConfiguration N)} {β c d : ℝ}

theorem proj_self_mem (A : Finset (Fin N)) (s : Spin N) : proj A s s ∈ Set.Icc (0 : ℝ) 1 := by
  have hn (B : Finset (Fin N)) : 0 ≤ proj B s s :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  refine ⟨hn A, (le_add_of_nonneg_right (hn Aᶜ)).trans_eq ?_⟩
  rw [proj_add_compl, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]

theorem Split.associated_oblique (D : Split A x y) (hν : Face.IsMaximal β x ν) (hβ : 0 < β)
    (hxy : x ≠ y) (hcd : c^2 + d^2 = 1) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Associated ν.toMeasure ((fun s => proj A s s) ∘ rotateSpin (oblique hxy hcd)) := by
  refine @associated_of_oblique N x y β c d ν _ hν hβ hxy hcd (continuous_diagonal A) ?_
  refine Eventually.of_forall fun m => ?_
  obtain ⟨S, C, hS⟩ := oblique_density D (quotient (m^2)) hβ.le
    (show 0 ≤ 1/(m : ℝ) by positivity) hxy hcd hc hd
  exact hS.associated

theorem Split.tilt_one (D : Split {x} x y) (hν : Face.IsMaximal β x ν) (hβ : 0 < β)
    (hxy : x ≠ y) (hcd : c^2 + d^2 = 1) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Associated ν.toMeasure (tilted (axisValue x) (axisValue y) 0 c d) ∧
      ∀ s, tilted (axisValue x) (axisValue y) 0 c d s ∈ Set.Icc 0 1 := by
  have he : tilted (axisValue x) (axisValue y) 0 c d =
      (fun s => proj {x} s s) ∘ rotateSpin (oblique hxy hcd) := by
    funext s
    rw [Function.comp_apply, proj_singleton]
    change (c * s.val x + d * s.val y)^2 + 0 =
      oblique hxy hcd s.val x * oblique hxy hcd s.val x
    rw [oblique_first, sq, add_zero]
  rw [he]
  exact ⟨D.associated_oblique hν hβ hxy hcd hc hd, fun s => proj_self_mem {x} _⟩

theorem Split.tilt_two (D : Split {x, z} x y) (hν : Face.IsMaximal β x ν) (hβ : 0 < β)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hcd : c^2 + d^2 = 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Associated ν.toMeasure (tilted (axisValue x) (axisValue y) (axisValue z ^ 2) c d) ∧
      ∀ s, tilted (axisValue x) (axisValue y) (axisValue z ^ 2) c d s ∈ Set.Icc 0 1 := by
  have he : tilted (axisValue x) (axisValue y) (axisValue z ^ 2) c d =
      (fun s => proj {x, z} s s) ∘ rotateSpin (oblique hxy hcd) := by
    funext s
    rw [Function.comp_apply, proj_pair hxz]
    change (c * s.val x + d * s.val y)^2 + s.val z ^ 2 =
      oblique hxy hcd s.val x * oblique hxy hcd s.val x +
        oblique hxy hcd s.val z * oblique hxy hcd s.val z
    rw [oblique_first, oblique_other hxy hcd hxz.symm hyz.symm, sq, sq]
  rw [he]
  exact ⟨D.associated_oblique hν hβ hxy hcd hc hd, fun s => proj_self_mem {x, z} _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
