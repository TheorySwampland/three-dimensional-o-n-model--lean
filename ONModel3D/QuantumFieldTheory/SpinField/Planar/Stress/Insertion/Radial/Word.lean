module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Kernel

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Radial

/-! Radial pairing on finite magnetic words in a punctured ball. Every
word is first sent into the positive-time half-space by the same chart. -/

open ScalarStressKernel

structure Word where
  length : ℕ
  label : Fin length → Fin 2
  point : Config 2 length
  distinct : Function.Injective point
  nonzero : ∀ i, point i ≠ 0
  inside : ∀ i, radius (point i) < 1

namespace Word

variable (a b : Word)

def outer : Config 2 a.length := inversion ∘ a.point

theorem outside (i : Fin a.length) : 1 < radius (a.outer i) := by
  rw [outer, Function.comp_apply, inv_radius (a.nonzero i)]
  exact (one_lt_inv₀ (radius_pos (a.nonzero i))).mpr (a.inside i)

theorem outer_distinct : Function.Injective a.outer :=
  inv_injective.comp a.distinct

theorem joint_distinct : Function.Injective (Fin.append a.outer b.point) :=
  Fin.append_injective_iff.mpr ⟨a.outer_distinct, b.distinct,
    fun i j h => ((b.inside j).trans (a.outside i)).ne (congrArg radius h.symm)⟩

theorem joint_ne (i : Fin (a.length + b.length)) : Fin.append a.outer b.point i ≠ 0 := by
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact inv_ne (a.nonzero i)
  | right i => rw [Fin.append_right]; exact b.nonzero i

theorem shift_off_pole (i : Fin (a.length + b.length)) :
    Fin.append a.outer b.point i + axisTime ≠ 0 := by
  apply shift_ne
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact (a.outside i).ne'
  | right i => rw [Fin.append_right]; exact (b.inside i).ne

def scale (Δ : ℝ) : ℝ := ∏ i, radius (a.point i) ^ (2 * Δ)
def poleScale (Δ : ℝ) : ℝ := ∏ i, radius (a.point i + axisTime) ^ (2 * Δ)

theorem scale_pos (Δ : ℝ) : 0 < a.scale Δ :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (radius_pos (a.nonzero i)) _

theorem poleScale_pos (Δ : ℝ) : 0 < a.poleScale Δ :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (radius_pos (shift_ne (a.inside i).ne)) _

theorem scale_outer (Δ : ℝ) :
    (∏ i, radius (a.outer i) ^ (2 * Δ)) = (a.scale Δ)⁻¹ := by
  rw [scale, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [outer, Function.comp_apply, inv_radius (a.nonzero i),
    Real.inv_rpow (radius_pos (a.nonzero i)).le]

theorem poleScale_outer (Δ : ℝ) :
    (∏ i, radius (a.outer i + axisTime) ^ (2 * Δ)) = a.poleScale Δ / a.scale Δ := by
  rw [poleScale, scale, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [outer, Function.comp_apply, shift_inverse_radius (a.nonzero i),
    Real.div_rpow (radius_pos (shift_ne (a.inside i).ne)).le (radius_pos (a.nonzero i)).le]

def positive : PositiveWord 2 (Fin 2) where
  length := a.length
  label := .inl ∘ a.label
  point := chart ∘ a.point
  distinct := chart_injective.comp a.distinct
  positive i := chart_positive (a.inside i)

end Word

def pairing (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (a b : Word) : ℝ :=
  (a.scale Δ)⁻¹ * spin G (a.length + b.length) (Fin.append a.label b.label)
    (Fin.append a.outer b.point)

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
