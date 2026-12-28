module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Summation

/-! Exact cutoff formula for a traceless microscopic stress. The
difference of the cutoff multiplies the radial field at the shifted
site. This keeps the product rule exact even across a sharp lattice
boundary. No derivative of the cutoff is approximated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete

open Critical MeasureTheory NonGaussian Stress.Fixed
open Stress.Fixed.Construction.Displacement renaming step → unitStep

variable (a : Spacing) (χ : Site → ℝ) (v : Fin 3 → Site → ℝ)

def radial (j : Fin 3) (z : Site) : ℝ := a.val * (z j : ℝ) - v j z

def edge (i j : Fin 3) (z : Site) : ℝ :=
  (a.val⁻¹ / 2) * ((χ (z + unitStep i) - χ z) * radial a v j (z + unitStep i) -
    (χ (z - unitStep i) - χ z) * radial a v j (z - unitStep i))

theorem edge_zero {i : Fin 3} {z : Site} (hp : χ (z + unitStep i) = χ z)
    (hm : χ (z - unitStep i) = χ z) (j : Fin 3) : edge a χ v i j z = 0 := by
  simp [edge, hp, hm]

theorem diff_coord (i j : Fin 3) (z : Site) :
    diff a i (fun u => a.val * (u j : ℝ)) z = if i = j then 1 else 0 := by
  have ha : 0 < a.val := a.property
  by_cases h : i = j
  · subst j
    simp only [diff, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub,
      Construction.Displacement.step_self, Int.cast_one, ite_true]
    field_simp
    ring
  · simp [diff, h]

theorem diff_radial (i j : Fin 3) (z : Site) :
    diff a i (fun y => χ y * radial a v j y) z =
      χ z * ((if i = j then 1 else 0) - diff a i (v j) z) + edge a χ v i j z := by
  rw [← diff_coord a i j z]
  simp only [diff, radial, edge]
  ring

theorem trace_cut (M : Fin 3 → Fin 3 → ℝ) (hm : ∑ i, M i i = 0) (z : Site) :
    ∑ j, ∑ i, diff a i (fun y => χ y * radial a v j y) z * M i j =
      (∑ j, ∑ i, edge a χ v i j z * M i j) -
        χ z * ∑ j, ∑ i, diff a i (v j) z * M i j := by
  have he (j i : Fin 3) : diff a i (fun y => χ y * radial a v j y) z * M i j =
      (if i = j then χ z * M i j else 0) - χ z * (diff a i (v j) z * M i j) +
        edge a χ v i j z * M i j := by
    rw [diff_radial]
    split <;> ring
  simp [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm]
  ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ} {B : ℝ} {U : Raw}
    (l : Fin n → Fin 2) (x : Fin n → Site)

/-- The masked velocity gradient is the sum of the vector insertion and
the stress supported at changes of the cutoff. -/
theorem cutoff (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (hχ : (Function.support χ).Finite) :
    (∑' z, χ z * ∑ j, ∑ i, diff a i (v j) z * moment ν l x (tensor a U i j) z) =
      (∑' z, ∑ j, χ z * radial a v j z * moment ν l x (vector a U j) z) +
        ∑' z, ∑ j, ∑ i, edge a χ v i j z * moment ν l x (tensor a U i j) z := by
  let W (j : Fin 3) (z : Site) := χ z * radial a v j z
  have hw (j) : (Function.support (W j)).Finite :=
    hχ.subset fun _ hz => left_ne_zero_of_mul hz
  have hg := by_parts l x a U hν hU W hw
  have hs := (summable_weight hχ (fun z =>
    ∑ j, ∑ i, diff a i (v j) z * moment ν l x (tensor a U i j) z)).hasSum
  have hb := (hg.add hs).congr_fun (g := fun z =>
    ∑ j, ∑ i, edge a χ v i j z * moment ν l x (tensor a U i j) z) (fun z => by
      simp only [W]
      rw [trace_cut a χ v (fun i j => moment ν l x (tensor a U i j) z)
        (moment_trace l x hν hU a z) z, sub_add_cancel])
  rw [hb.tsum_eq]
  simp only [W]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete
end
