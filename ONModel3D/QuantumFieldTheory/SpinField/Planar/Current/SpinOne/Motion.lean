module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Generator

/-!
# Rotation, dilation and the translation Gram relation

Derivatives in the direction and in the width recover the rotation and
scale generators of the antisymmetric pair. The commutator formula for
magnetic words then applies to the signed sum over the two color orders.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT Stress Stress.Insertion
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open Stress.Insertion.Radial (Space Good state state_smooth inner_state spin conformal_spin)
open Stress.Shear (endpoints endpoints_good endpoints_smooth endpoints_fixed Direction)
open Stress.Shear.Angle (Regular Isotropic Gram Lowering twist e rhs)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ r : ℝ}

private theorem motion (x v : Point 2) (r t : ℝ) :
    endpoints r (x + t • v) = endpoints r x + t • endpoints r v := by
  funext i
  fin_cases i <;> simp [endpoints] <;> module

theorem shell_gradient (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) (x : Point 2) (hx : radius x = 1) (v : Point 2) :
    fderiv ℝ (shell G Δ r) x v = shellGradient G Δ r x (endpoints r v) := by
  apply (Radial.through ((shell_regular hc hr hr' x hx).differentiableAt (by simp)) v).unique
  rw [shellGradient_apply]
  simp only [shell, motion]
  refine HasDerivAt.fun_sum fun i _ => ?_
  exact (Radial.through (Radial.state_deriv hc (labels i)
    (endpoints_good hr hr' x hx)).differentiableAt (endpoints r v)).const_smul
      (sign i * r ^ (2 * Δ))

private theorem rotation_vector (r : ℝ) (x : Point 2) (i j : Fin 3) :
    endpoints r (x j • e i - x i • e j) =
      Radial.angular (endpoints r x) i j := by
  funext k
  fin_cases k <;> simp [endpoints, Radial.angular, e] <;> module

theorem shell_twist (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) (x : Point 2) (hx : radius x = 1) (i j : Fin 3) :
    twist i j (shell G Δ r) x =
      ∑ k : Fin 2, (sign k * r ^ (2 * Δ)) • Radial.M G Δ (labels k) (endpoints r x) i j := by
  rw [twist, shell_gradient hc hr hr' x hx, rotation_vector, shellGradient_apply]
  rfl

private theorem endpoints_scale (r : ℝ) (x : Point 2) :
    endpoints r x = r • endpoints 1 x := by
  funext i
  fin_cases i <;> simp [endpoints]

private theorem endpoints_deriv (r : ℝ) (x : Point 2) :
    HasDerivAt (fun t => endpoints t x) (endpoints 1 x) r := by
  have h := (hasDerivAt_id' r).smul_const (endpoints 1 x)
  rw [one_smul] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => endpoints_scale t x)

private theorem scaled_leg (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) (x : Point 2) (hx : radius x = 1) (i : Fin 2) :
    HasDerivAt (fun t => (sign i * t ^ (2 * Δ)) • state G Δ (labels i) (endpoints t x))
      (r⁻¹ • ((sign i * r ^ (2 * Δ)) • Radial.D G Δ (labels i) (endpoints r x))) r := by
  have hp := (Real.hasDerivAt_rpow_const (p := 2 * Δ) (Or.inl hr.ne')).const_mul (sign i)
  have he := Radial.state_deriv hc (labels i) (endpoints_good hr hr' x hx)
  have hs := he.comp_hasDerivAt r (f := fun t => endpoints t x) (endpoints_deriv r x)
  have h := hp.smul hs
  refine h.congr_deriv ?_
  have hv : fderiv ℝ (state G Δ (labels i)) (endpoints r x) (endpoints r x) =
      r • fderiv ℝ (state G Δ (labels i)) (endpoints r x) (endpoints 1 x) := by
    rw [← map_smul, ← endpoints_scale]
  rw [Radial.D, hv, Real.rpow_sub hr, Real.rpow_one]
  simp only [Function.comp_apply, smul_add]
  congr 1
  · rw [smul_comm r⁻¹ (sign i * r ^ (2 * Δ)), inv_smul_smul₀ hr.ne']
  · rw [smul_smul, smul_smul]
    congr 1
    norm_num
    ring

theorem shell_derivative (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) (x : Point 2) (hx : radius x = 1) :
    HasDerivAt (fun t => shell G Δ t x) (r⁻¹ • shellD G Δ r x) r := by
  rw [shellD_eq, Finset.smul_sum]
  exact HasDerivAt.fun_sum fun i _ => scaled_leg hc hr hr' x hx i

theorem shellD_deriv (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) (x : Point 2) (hx : radius x = 1) :
    shellD G Δ r x = r • deriv (fun t => shell G Δ t x) r := by
  rw [(shell_derivative hc hr hr' x hx).deriv, smul_inv_smul₀ hr.ne']

private theorem sum_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i j : Fin 3) (p q a b u d m : Fin 2 → E) (w : Fin 2 → ℝ)
    (h : ∀ k l, ⟪p k, q l⟫ = rhs i j ⟪a k, b l⟫ ⟪u k, d l⟫ ⟪u k, m l⟫) :
    ⟪∑ k, w k • p k, ∑ l, w l • q l⟫ = rhs i j
      ⟪∑ k, w k • a k, ∑ l, w l • b l⟫
      ⟪∑ k, w k • u k, ∑ l, w l • d l⟫ ⟪∑ k, w k • u k, ∑ l, w l • m l⟫ := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h]
  by_cases hij : i = j <;> simp only [rhs, hij, ↓reduceIte, Fin.sum_univ_two] <;> ring

theorem shell_gram (hc : G.IsConformal (fun _ => Δ)) (hr : 0 < r) (hr' : r < 1) :
    Gram (shell G Δ r) (shellD G Δ r) (shellP G Δ r) (shellK G Δ r) := by
  refine ⟨shell_regular hc hr hr', shellD_regular hc hr hr',
    shellP_regular hc hr hr', shellK_regular hc hr hr', ?_⟩
  intro i j x y hx hy
  rw [shell_twist hc hr hr' y hy, shellP_eq, shellP_eq, shellK_eq, shellK_eq, shellD_eq,
    shell]
  apply sum_gram (w := fun i => sign i * r ^ (2 * Δ))
  intro k l
  exact Radial.gram_P hc (labels k) (endpoints_good hr hr' x hx) (labels l)
    (endpoints_good hr hr' y hy) i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
