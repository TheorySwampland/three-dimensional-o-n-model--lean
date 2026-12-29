module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Spatial
import Mathlib.Tactic.Ring

/-! Orthogonal covariance of exterior vector readings determines
the orthogonal action on their radial representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl

open QFTInfra.CFT
open Stress.Geometry (radius_mulVec)
open Stress.Insertion.Radial
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
  {q : Fin 3 → Space G Δ} {f : Fin 3 → ScalarEntries}

theorem vector_covariant_scaled (hc : G.IsConformal (fun _ => Δ)) (c : ℝ)
    (hr : ∀ i, Sphere.Reads (fun n l y x => c * f i n l y x) (q i))
    (hs : ∀ (a : Word) (B : Stress.Tensor), B.transpose * B = 1 → ∀ i,
      f i a.length a.label (B.mulVec ∘ a.outer) 0 =
        ∑ j, B i j * f j a.length a.label a.outer 0) :
    ∀ B : Stress.Tensor, B.transpose * B = 1 →
      ∀ i, spatial G Δ B (q i) = ∑ j, B j i • q j := by
  intro B hB i
  apply inner_vector_ext
  intro a
  have hBB : B * B.transpose = 1 := mul_eq_one_comm.mp hB
  have hBt : B.transpose.transpose * B.transpose = 1 := by
    rw [Matrix.transpose_transpose, hBB]
  let b := (a.good.spatial hBt).word a.label
  have hback : spatial G Δ B (vector G Δ b) = vector G Δ a := by
    rw [spatial_vector hc hB, shifted, vector_eq_state]
    change state G Δ a.label (B.mulVec ∘ (B.transpose.mulVec ∘ a.point)) =
      state G Δ a.label a.point
    congr 1
    funext k
    simp only [Function.comp_apply, Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec]
  have houter : b.outer = B.transpose.mulVec ∘ a.outer :=
    funext fun k => inv_spatial hBt (a.point k)
  have hscale : b.scale Δ = a.scale Δ := by
    unfold Word.scale
    exact Finset.prod_congr rfl fun k _ =>
      congrArg (fun t : ℝ => t^(2*Δ)) (radius_mulVec hBt (a.point k))
  calc
    ⟪spatial G Δ B (q i), vector G Δ a⟫_ℝ = ⟪q i, vector G Δ b⟫_ℝ := by
      rw [← hback, spatial_inner hc hB]
    _ = _ := by
      simp only [sum_inner, real_inner_smul_left, hr i b, fun j => hr j a,
        Sphere.test, houter, hscale]
      change (Real.sqrt 2)^a.length * (c * f i a.length a.label (B.transpose.mulVec ∘ a.outer) 0) /
        a.scale Δ = ∑ j, B j i * ((Real.sqrt 2)^a.length * (c * f j a.length a.label a.outer 0) /
          a.scale Δ)
      rw [hs a B.transpose hBt i]
      simp only [Matrix.transpose_apply, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring

theorem vector_covariant (hc : G.IsConformal (fun _ => Δ))
    (hr : ∀ i, Sphere.Reads (f i) (q i))
    (hs : ∀ (a : Word) (B : Stress.Tensor), B.transpose * B = 1 → ∀ i,
      f i a.length a.label (B.mulVec ∘ a.outer) 0 =
        ∑ j, B i j * f j a.length a.label a.outer 0) :
    ∀ B : Stress.Tensor, B.transpose * B = 1 →
      ∀ i, spatial G Δ B (q i) = ∑ j, B j i • q j := by
  refine vector_covariant_scaled hc 1 (fun i a => ?_) hs
  simpa only [Sphere.test, one_mul] using hr i a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl
end
