module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Pin

/-!
# Removing the grid at a fixed stress width

Allow arbitrary moving lattice representatives and any finite list
of exterior magnetic differences. This approximation will be used
before sending the stress width to zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
open Insertion.Radial (Index color dir)
open Shell.Visitor (physical labels sites points)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}

theorem fixed (hG : Z.Profile ν z G) (hn : Tendsto n atTop atTop)
    (ht : 0 < t) (hsep : Clear ![x] ![t] y)
    (A : Tensor) (l : Fin m → Fin 2) (I : List (Fin m × Fin 3))
    {u : ℕ → Site} {v : ℕ → Fin m → Site}
    (hu : Tendsto (fun j => position (mesh (n j)) (u j)) atTop (𝓝 x))
    (hv : Tendsto (fun j => position (mesh (n j)) ∘ v j) atTop (𝓝 y)) :
    Tendsto (fun j => differences (mesh (n j)) I (pin ν Z z Δ B A l t j (u j)) (v j))
      atTop (𝓝 (derivatives I (split G c Δ B 1 ![A] ![x] ![t] m l) y)) := by
  let W := fun j => Shell.Visitor.width t (mesh (n j))
  let P := fun i w => target G c (labels l i) (points t (x, w) i)
  let a := Insertion.Radial.coefficient Δ B (Real.sqrt 2 * t) A
  have he : split G c Δ B 1 ![A] ![x] ![t] m l =
      fun w => ∑ i, a i * P i w := funext (split_one G c Δ B A x t l)
  have hd (i : Index) : Function.Injective (withCenter (points t (x,y) i)) := hsep i
  have hp (i : Index) : AnalyticAt ℝ (P i) y :=
    pair_analytic hG (labels l i) (u := x + (Real.sqrt 2 * t) • dir i)
      (v := x - (Real.sqrt 2 * t) • dir i) (hd i)
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  have hr := Shell.Visitor.spread_tendsto ha ht
  rw [he, derivatives_sum a P hp]
  simp only [pin_eq, differences_expansion]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have hh := ((hr.const_mul (Real.sqrt 2)).const_mul 2).rpow_const
    (p := 2 * Δ - 3) (Or.inl (by positivity))
  refine (((hh.div_const 2).const_mul (-(3 * Δ) / (8 * Real.pi * B))).mul_const
    (weight A i.1 i.2.1)).mul ?_
  have hq : Tendsto (fun j => Shell.Visitor.locate (mesh (n j)) (u j, v j)) atTop
      (𝓝 (x,y)) := hu.prodMk_nhds hv
  let d := fun j => offset (W j).val i.1 i.2.1
  exact pair_limit (u := fun j => u j + d j) (v := fun j => u j - d j) (w := v)
    (a := x + (Real.sqrt 2 * t) • dir i) (b := x - (Real.sqrt 2 * t) • dir i)
    hG (Shell.Visitor.tendsto_sites (q := fun j => (u j, v j)) hr hq i) (hd i) (labels l i) I

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active
end
