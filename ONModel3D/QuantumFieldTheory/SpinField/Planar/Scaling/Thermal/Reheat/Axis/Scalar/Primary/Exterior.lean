module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Smooth

/-! Derivatives against exterior words detect raised radial vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (evaluate)
open scoped InnerProductSpace

theorem gradient_raised {G : ScalarStressKernel 2 (Fin 2)} {Δ r : ℝ} {x : Space G Δ}
    {T : Fin 3 → Fin 3 → Space G Δ} (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hx : Eigen G Δ 3 x) (hT : ∀ i j, Eigen G Δ 3 (T i j))
    (he : ∀ (a : Word) (j : Fin 3),
      fderiv ℝ (fun z => evaluate G Δ a.label z a.outer x) 0 (axis j) =
        ∑ i, fderiv ℝ (fun z => evaluate G Δ a.label z a.outer (T i j)) 0 (axis i))
    (hr : Regular r) (j : Fin 3) :
    raised G Δ hr.radius j x = ∑ i, raised G Δ hr.radius i (T i j) := by
  apply inner_vector_ext
  intro a
  have hinj : Function.Injective (Fin.cons 0 a.outer) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨i, hi⟩ => exterior_ne a.outside i hi, a.outer_distinct⟩
  have hmag : magnify 1 ((0 : Point 2), a.outer) = a.outer := by
    funext i
    simp [magnify]
  have hinv : inversion ∘ magnify 1 ((0 : Point 2), a.outer) = a.point := by
    rw [hmag]
    funext i
    exact inv_twice (a.point i)
  have hder {v : Space G Δ} (hv : Eigen G Δ 3 v) (i : Fin 3) :
      fderiv ℝ (fun z => evaluate G Δ a.label z a.outer v) 0 (axis i) =
        size Δ a.point * ⟪v, K G Δ a.label a.point i⟫_ℝ := by
    have hd : ∀ i, 1 < radius (magnify 1 ((0 : Point 2), a.outer) i) := by
      rw [hmag]
      exact a.outside
    simpa only [hinv, Real.one_rpow, one_mul] using
      Mirror.evaluate_derivative hc hb hv a.label hinj one_pos hd i
  have hpair {v : Space G Δ} (hv : Eigen G Δ 3 v) (i : Fin 3) :
      ⟪raised G Δ hr.radius i v, vector G Δ a⟫_ℝ =
        r^(3:ℝ) * ⟪v, K G Δ a.label a.point i⟫_ℝ := by
    rw [← lift_raw, raised_adjoint hc hb (transverse_bound hc hb) hr, hv r hr.radius,
      real_inner_smul_left, K₀, lin_raw, Word.K]
  have h := he a j
  simp only [hder hx, fun i => hder (hT i j) i, ← Finset.mul_sum] at h
  have hk := mul_left_cancel₀ (size_pos Δ a.good).ne' h
  simp only [sum_inner, hpair hx, fun i => hpair (hT i j) i, ← Finset.mul_sum, hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
