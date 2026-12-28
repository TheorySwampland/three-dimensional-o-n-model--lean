module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Mirror

/-! The full finite Gram matrix transforms by the primary weights. Thus
the comparison is isometric for arbitrary signed combinations, with
a constant independent of the word lengths and number of summands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace ContDiff

open Stress.Geometry

variable {ρ Δ p : ℝ} {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)}
    {c : Part} {a : Word} {m : ℕ}

theorem weight_pair (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hρ : 0 < ρ) (a b : Word) :
    weight Δ ρ 1 a * weight Δ ρ 1 b * planePair K ρ (push hρ a) (push hρ b) =
      ⟪radialVector (magneticExtension K) Δ ρ a,
        radialVector (magneticExtension K) Δ ρ b⟫_ℝ := by
  rw [weight_one hρ, weight_one hρ, planePair_push hc, radialVector, radialVector,
    real_inner_smul_left, real_inner_smul_right, inner_vector hc, Nat.cast_add,
    neg_add, add_mul, Real.rpow_add hρ]
  have ha := (a.poleScale_pos Δ).ne'
  have hb := (b.poleScale_pos Δ).ne'
  field_simp

/-- Equality (1) of the spherical energy argument. -/
theorem planeNorm_push (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hρ : 0 < ρ) {ι : Type} [Fintype ι] (a : ι → Word) (u : ι → ℝ) :
    planeNorm K ρ (fun i => push hρ (a i)) (fun i => u i * weight Δ ρ 1 (a i)) =
      ‖∑ i, u i • radialVector (magneticExtension K) Δ ρ (a i)‖ := by
  let x := ∑ i, u i • radialVector (magneticExtension K) Δ ρ (a i)
  have he : Real.sqrt ⟪x, x⟫_ℝ = ‖x‖ := by
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  refine Eq.trans ?_ he
  unfold planeNorm x
  congr 1
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, ← weight_pair hc hρ]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere
end
