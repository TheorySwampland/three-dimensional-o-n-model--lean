module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Bound

/-! First-order rigid part of a general velocity. The convention is
right cross product with the angular velocity, as in the measurement
chain. Its complementary symmetric part is the prescribed strain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Matrix


abbrev Differential := Point 2 →L[ℝ] Point 2

def angular (D : Differential) : Point 2 :=
  ![(D (Pi.single 2 1) 1 - D (Pi.single 1 1) 2) / 2,
    (D (Pi.single 0 1) 2 - D (Pi.single 2 1) 0) / 2,
    (D (Pi.single 1 1) 0 - D (Pi.single 0 1) 1) / 2]

def symmetric (D : Differential) : Tensor :=
  Matrix.of fun i j => (D (Pi.single i 1) j + D (Pi.single j 1) i) / 2

def jet (v : Point 2 → Point 2) (D : Point 2 → Differential) : Mesh.Chain.Jet :=
  fun x => (v x - x ⨯₃ angular (D x), angular (D x))

def rigid (v : Point 2 → Point 2) : Mesh.Chain.Jet := jet v (fderiv ℝ v)

theorem velocity_jet (v : Point 2 → Point 2) (D : Point 2 → Differential) (x y : Point 2) :
    Mesh.Chain.velocity (jet v D x) y = v x + (y - x) ⨯₃ angular (D x) := by
  simp only [jet, Mesh.Chain.velocity, map_sub, LinearMap.sub_apply]
  abel

theorem angular_norm (D : Differential) : ‖angular D‖ ≤ ‖D‖ := by
  have hc (i j : Fin 3) : |D (Pi.single i 1) j| ≤ ‖D‖ := by
    refine (Mesh.Chain.coord _ _).trans ((D.le_opNorm _).trans ?_)
    rw [Pi.norm_single, norm_one, mul_one]
  have he (i j : Fin 3) : |(D (Pi.single i 1) j - D (Pi.single j 1) i) / 2| ≤ ‖D‖ := by
    rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ)), div_le_iff₀ (by norm_num)]
    exact (abs_sub _ _).trans ((add_le_add (hc i j) (hc j i)).trans_eq (mul_two _).symm)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact he 2 1
  · exact he 0 2
  · exact he 1 0

theorem split (D : Differential) (x : Point 2) :
    D x = symmetric D *ᵥ x + x ⨯₃ angular D := by
  rw [← ward_directional D x, Fin.sum_univ_three]
  funext i
  conv_rhs => rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp [symmetric, cross_apply, angular] <;> ring

theorem differential_field (v : Fin 3 → RealTest) (x a : Point 2) (i : Fin 3) :
    fderiv ℝ (field v) x a i = fderiv ℝ (v i) x a := by
  have h := hasFDerivAt_pi.mpr (fun j => (v j).differentiableAt.hasFDerivAt (x := x))
  change fderiv ℝ (fun u j => v j u) x a i = _
  rw [h.fderiv]
  rfl

theorem symmetric_eq (v : Fin 3 → RealTest) (x : Point 2) :
    symmetric (fderiv ℝ (field v) x) = strain v x := by
  ext i j
  simp only [symmetric, strain, Matrix.of_apply, differential_field]

theorem affine_field (v : Fin 3 → RealTest) (o x : Point 2) :
    field v o + fderiv ℝ (field v) o (x - o) =
      Mesh.Chain.velocity (rigid (field v) o) x + strain v o *ᵥ (x - o) := by
  rw [rigid, velocity_jet, split (fderiv ℝ (field v) o), symmetric_eq]
  abel

/-- A local size estimate on the velocity and its derivative gives all
three estimates needed by the chain. -/
theorem localBound {v : Point 2 → Point 2} {D : Point 2 → Differential}
    {o : Point 2} {r C : ℝ} {k : ℕ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hv : ∀ x, ‖x - o‖ ≤ r → ‖v x‖ ≤ C * r ^ (k+1))
    (hd : ∀ x, ‖x - o‖ ≤ r → ‖D x‖ ≤ C * r ^ k) :
    Mesh.Chain.LocalBound (jet v D) (triangle v) o r (24 * C) k := by
  have ha (x : Point 2) (hx : ‖x - o‖ ≤ r) :
      ‖angular (D x)‖ ≤ C * r ^ k := (angular_norm _).trans (hd x hx)
  constructor
  · intro x hx
    exact (ha x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro x hx
    change ‖Mesh.Chain.velocity (jet v D x) o‖ ≤ _
    rw [velocity_jet]
    have hcross := (Mesh.Chain.cross_bound (o - x) (angular (D x))).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (show ‖o - x‖ ≤ r by rw [norm_sub_rev]; exact hx)
        (by norm_num : (0 : ℝ) ≤ 2)) (ha x hx) (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add (hv x hx) hcross).trans ?_)
    rw [pow_succ]
    linarith only [show 0 ≤ C * r ^ k * r from by positivity]
  · intro x y z hx hy hz
    refine (triangle_le hx hy hz hv).trans_eq ?_
    rw [pow_add r k 3, pow_succ]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux
end
