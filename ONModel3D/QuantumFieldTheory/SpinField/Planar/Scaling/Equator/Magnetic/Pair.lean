module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
import ONModel3D.QuantumFieldTheory.SpinField.Critical.PairKernel

/-! Translate the real-component limit to the dot-product two-point
function. The undivided spin covariance has twice the component value. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Stress (position)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    {a : ℕ → Spacing} {x y : Point 2} {u v : ℕ → Site}

private theorem pair_formula (hν : IsFreeBoundaryState betaChi ν) (l : Fin 2 → Fin 2)
    (i j : Site) : spinMoment ν l ![i, j] =
      if l 0 = l 1 then twoPoint ν (i - j) / 2 else 0 := by
  let h := Mesh.input_of_free hν
  simp only [spinMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases he : l 0 = l 1
  · rw [ite_eq_left he, he, h.symmetric.coordinate_pair h.reflected.stationary (l 1) i j,
      ← Threshold.twoPoint_eq, ← Threshold.twoPoint_neg hν (j - i), neg_sub]
    norm_num
  rw [ite_eq_right he, h.symmetric.coordinate_pair_zero he]

theorem twoPoint_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun k => law ν S (probeUnit ν S p) (a k)) atTop (𝓝 μ))
    (hne : x ≠ y) (hu : Tendsto (fun k => position (a k) (u k)) atTop (𝓝 x))
    (hv : Tendsto (fun k => position (a k) (v k)) atTop (𝓝 y)) :
    Tendsto (fun k => (probeUnit ν S p (a k)).val ^ 2 * twoPoint ν (u k - v k)) atTop
      (𝓝 (2 * kernel μ 2 ![0, 0] ![x, y])) := by
  have hi : Function.Injective (![x, y] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hne
  have ht : Tendsto (fun k => position (a k) ∘ ![u k, v k]) atTop (𝓝 ![x, y]) := by
    refine tendsto_pi_nhds.mpr ?_
    intro i
    fin_cases i
    · exact hu
    · exact hv
  refine ((tendsto hν hS hp ha hl ![0, 0] hi ht).const_mul 2).congr fun k => ?_
  simp only [pair_formula hν, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true]
  ring

theorem grid_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun k => law ν S (probeUnit ν S p) (a k)) atTop (𝓝 μ)) (hne : x ≠ y) :
    Tendsto (fun k => grid ν (probeUnit ν S p) (a k) x y) atTop
      (𝓝 (2 * kernel μ 2 ![0, 0] ![x, y])) := by
  have ht := Ratio.tendsto_atBot_of_vanishing ha
  exact twoPoint_limit hν hS hp ha hl (u := fun k => cell (a k) x) (v := fun k => cell (a k) y)
    hne ((tendsto_rounded x).comp ht) ((tendsto_rounded y).comp ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic
