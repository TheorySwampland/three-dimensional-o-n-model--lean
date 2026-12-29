module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Spatial

/-! Exterior word tests determine internal invariance, orthogonal
invariance, and vanishing traces of the representing vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Sphere

open QFTInfra.CFT
open Stress.Geometry (radius_mulVec)
open Stress.Insertion.Radial
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {A : ScalarEntries} {v : Space G Δ}

theorem Reads.internal (h : Reads A v)
    (hi : ∀ a : Word, ¬Mirror.Balanced a.label → A a.length a.label a.outer 0 = 0) :
    Mirror.Internal v := by
  intro a ha
  rw [h a, test, hi a ha, mul_zero, zero_div]

theorem Reads.fixed (h : Reads A v) (hc : G.IsConformal (fun _ => Δ))
    (hs : ∀ (a : Word) (B : Stress.Tensor), B.transpose * B = 1 →
      A a.length a.label (B.mulVec ∘ a.outer) 0 = A a.length a.label a.outer 0) :
    ∀ B : Stress.Tensor, B.transpose * B = 1 → spatial G Δ B v = v := by
  intro B hB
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
    funext i
    simp only [Function.comp_apply, Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec]
  have houter : b.outer = B.transpose.mulVec ∘ a.outer :=
    funext fun i => inv_spatial hBt (a.point i)
  have hscale : b.scale Δ = a.scale Δ := by
    unfold Word.scale
    exact Finset.prod_congr rfl fun i _ =>
      congrArg (fun z : ℝ => z^(2*Δ)) (radius_mulVec hBt (a.point i))
  calc
    ⟪spatial G Δ B v, vector G Δ a⟫_ℝ = ⟪v, vector G Δ b⟫_ℝ := by
      rw [← hback, spatial_inner hc hB]
    _ = ⟪v, vector G Δ a⟫_ℝ := by
      rw [h b, h a, test, test, hscale, houter]
      change (Real.sqrt 2)^a.length * A a.length a.label (B.transpose.mulVec ∘ a.outer) 0 /
        a.scale Δ = _
      rw [hs a B.transpose hBt]

theorem Reads.trace {T : Fin 3 → Space G Δ} {F : Fin 3 → ScalarEntries}
    (h : ∀ i, Reads (F i) (T i)) (ht : ∀ a : Word, ∑ i, F i a.length a.label a.outer 0 = 0) :
    ∑ i, T i = 0 := by
  apply inner_vector_ext
  intro a
  simp only [sum_inner, inner_zero_left, fun i => h i a, test, ← Finset.sum_div,
    ← Finset.mul_sum, ht a, mul_zero, zero_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Sphere
end
