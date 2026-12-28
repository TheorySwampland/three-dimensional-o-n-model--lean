module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Flow
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Putting the ordinary scaled tests in the radial integral gives
the same dilation as the spectral flow. The Jacobian cancels the
three-dimensional density factor in each test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ : Type} [Fintype ι] {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

open Insertion.Radial (Space BoundedOrbit flow Band state energy)

variable {n : ℕ} {f : Fin n → RealTest} {r : Spacing} {p : ℝ} {v : Space G Δ}

private theorem integral_scale (F : Config 2 n → Space G Δ) (r : Spacing) :
    (∫ y, F y) = r.val^(3*n) • ∫ y : Config 2 n, F (r.val • y) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  have hd : Module.finrank ℝ (Config 2 n) = 3*n := by
    change Module.finrank ℝ (Fin n → Point 2) = 3*n
    rw [Module.finrank_pi_fintype]
    simp [Point, Nat.mul_comm]
  rw [Measure.integral_comp_smul_of_nonneg volume F r.val (hR := r.property.le), hd,
    smul_inv_smul₀ (pow_ne_zero _ r.property.ne')]

theorem placeTest_zero (Δ : ℝ) (r : Spacing) (f : RealTest) (x : Point 2) :
    placeTest Δ r 0 f (r.val • x) = r.val ^ (Δ - 3) * f x := by
  simpa only [add_zero] using placeTest_image Δ r 0 f x

theorem placed_window (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hr : r.val ≤ 1) (l : Fin n → Fin 2) (hf : Valid f) :
    window G Δ l (placeTest Δ r 0 ∘ f) = flow G Δ r.val (window G Δ l f) := by
  rw [flow_window hc hb ⟨r.property, hr⟩ l hf, window, integral_scale _ r, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply, Pi.smul_apply, placeTest_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul]
  have he : r.val^(3*n) * (r.val ^ (Δ-3))^n = energy Δ n r.val := by
    rw [pow_mul, ← mul_pow, ← Real.rpow_natCast r.val 3, ← Real.rpow_add r.property,
      show ((3:ℕ):ℝ) + (Δ-3) = Δ by push_cast; ring]
    rfl
  rw [← mul_assoc, he, mul_comm]

namespace Table

variable {A : Table ι}

theorem vector_place (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ha : A.valid) (hr : r.val ≤ 1) :
    vector G Δ (A.place Δ r 0) = flow G Δ r.val (vector G Δ A) := by
  rw [vector, vector, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact congrArg (A.coeff i • ·) (placed_window hc hb hr (A.term i).l (ha i))

theorem vector_approx (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ha : A.valid) (hr : r.val ≤ 1) :
    vector G Δ (A.approx Δ r 0) = r.val ^ (-3 : ℝ) • flow G Δ r.val (vector G Δ A) := by
  rw [approx, vector_mul, vector_place hc hb ha hr]

theorem radial_error (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ha : A.valid) (hr : r.val ≤ 1) (hp : 0 ≤ p) (hv : Mode G Δ 3 v)
    (hw : vector G Δ A - v ∈ (Band G Δ p)ᗮ) :
    ‖vector G Δ (A.approx Δ r 0) - v‖ ≤ r.val ^ (p-3) * ‖vector G Δ A - v‖ := by
  rw [vector_approx hc hb ha hr]
  exact error hc hb ⟨r.property, hr⟩ hp hv hw

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
