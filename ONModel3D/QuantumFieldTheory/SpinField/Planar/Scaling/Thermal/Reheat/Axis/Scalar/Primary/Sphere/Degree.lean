module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere

/-! The exterior scaling law determines the radial degree of the vector
represented by the sphere readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Sphere

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open Stress.Multiple.Expansion (outerState)
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {A : ScalarEntries} {v : Space G Δ}

theorem Reads.degree (h : Reads A v) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (ha : Scaled Δ A) : Eigen G Δ 3 v := by
  intro t ht
  apply inner_vector_ext
  intro a
  let y := t⁻¹ • a.outer
  have ht' : 0 < t⁻¹ := inv_pos.mpr ht.1
  have hy : Function.Injective y :=
    fun _ _ he => a.outer_distinct (smul_right_injective _ ht'.ne' he)
  have hout (i : Fin a.length) : 1 < radius (y i) := by
    change 1 < radius (t⁻¹ • a.outer i)
    rw [radius_smul ht'.le]
    exact one_lt_mul_of_le_of_lt ((one_le_inv₀ ht.1).mpr ht.2) (a.outside i)
  have hcons : Function.Injective (Fin.cons (0 : Point 2) y) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨i, hi⟩ => exterior_ne hout i hi, hy⟩
  have hmag : magnify t ((0 : Point 2), y) = a.outer := by
    funext i
    change t • (t⁻¹ • a.outer i - 0) = a.outer i
    rw [sub_zero, smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul]
  have hA := ha a.label y 0 hcons t ht.1
  rw [hmag, Real.rpow_add ht.1, ← energy_eq Δ a.length ht.1] at hA
  have hflow : energy Δ a.length t *
        ⟪Stress.Insertion.Radial.flow G Δ t v, outerState G Δ a.label a.outer⟫_ℝ =
      energy Δ a.length t * ⟪t ^ (3 : ℝ) • v, outerState G Δ a.label a.outer⟫_ℝ := by
    calc
      _ = ⟪v, outerState G Δ a.label y⟫_ℝ := by
        rw [show y = t⁻¹ • a.outer from rfl, Mirror.flow_outer hc hb a.label a.outer_distinct
          a.outside ht, real_inner_smul_right, flow_symm hc hb ht]
      _ = _ := by
        rw [h.exterior a.label hy hout, hA, real_inner_smul_left,
          h.exterior a.label a.outer_distinct a.outside]
        ring
  have he := mul_left_cancel₀ (energy_pos Δ a.length ht.1).ne' hflow
  have hinv : inversion ∘ a.outer = a.point := funext fun i => inv_twice (a.point i)
  have hword : outerState G Δ a.label a.outer = a.scale Δ • vector G Δ a := by
    change size Δ (inversion ∘ a.outer) • state G Δ a.label (inversion ∘ a.outer) = _
    rw [hinv, vector_eq_state]
    rfl
  rw [hword, real_inner_smul_right, real_inner_smul_right] at he
  exact mul_left_cancel₀ (a.scale_pos Δ).ne' he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Sphere
end
