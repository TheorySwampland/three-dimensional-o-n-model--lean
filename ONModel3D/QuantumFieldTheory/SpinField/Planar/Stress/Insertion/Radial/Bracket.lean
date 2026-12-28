module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Adjoint
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! The bracket only differentiates the finite-dimensional conformal
vector fields. No domain of an unbounded operator in the Hilbert space
is used. -/

variable {n : ℕ} {x : Config 2 n} {p : Point 2}
  {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

theorem ray_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

theorem through {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E → H} {x : E}
    (hf : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have hd : HasFDerivAt f (fderiv ℝ f x) (x + (0:ℝ) • v) := by simpa using hf.hasFDerivAt
  exact hd.comp_hasDerivAt 0 (ray_deriv x v)

theorem step_square (hp : p ≠ 0) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => radius (p + t • axis j) ^ 2) (2 * p j) 0 := by
  have hd := (through ((radius_smooth hp).differentiableAt (by simp)) (axis j)).fun_pow 2
  rw [radius_partial hp] at hd
  simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd

  have hn := (radius_pos hp).ne'
  convert hd using 1
  field_simp

theorem step_entry (p : Point 2) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => (p + t • axis j) i) (axis (d:=2) j i) 0 :=
  hasDerivAt_pi.mp (ray_deriv p (axis j)) i

theorem special_step (hx : Good x) (i j : Fin 3) :
    HasDerivAt (fun t => special (step x j t) i)
      ((2 * axis (d:=2) j i) • x - (2:ℝ) • angular x i j) 0 := by
  refine hasDerivAt_pi.mpr fun k => ?_
  have hd := (((step_entry (x k) i j).const_mul 2).fun_smul
    (ray_deriv (x k) (axis j))).fun_sub
      ((step_square (hx.2.1 k) j).smul_const (axis i))
  simp only [zero_smul, add_zero] at hd
  convert hd using 1 <;> try rfl
  simp only [Pi.sub_apply, Pi.smul_apply, angular]
  module

theorem specialCoefficient_step (Δ : ℝ) (x : Config 2 n) (i j : Fin 3) :
    HasDerivAt (fun t => specialCoefficient Δ (step x j t) i)
      ((2 * axis (d:=2) j i) * (n * Δ)) 0 := by
  have hd := (HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => step_entry (x k) i j)).const_mul (2*Δ)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hd
  convert hd using 1 <;> try rfl
  ring

theorem hessian (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hx : Good x) (v : Config 2 n) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (state G Δ l) (x + t • v))
      (fderiv ℝ (fderiv ℝ (state G Δ l)) x v) 0 :=
  through (((state_smooth hc l hx).fderiv_right (m := ∞)
    (by simp)).differentiableAt (by simp)) v

theorem P_deriv (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hx : Good x) (v : Config 2 n) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => P G Δ l (x + t • v) j)
      (fderiv ℝ (fderiv ℝ (state G Δ l)) x v (translation n j)) 0 := by
  have hd := (hessian hc l hx v).clm_apply (hasDerivAt_const (0:ℝ) (translation n j))
  rw [map_zero, add_zero] at hd
  exact hd

theorem K_step (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hx : Good x) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => K G Δ l (step x j t) i)
      (fderiv ℝ (fderiv ℝ (state G Δ l)) x (special x i) (translation n j) +
       specialCoefficient Δ x i • P G Δ l x j +
       (2 * axis (d:=2) j i) • D G Δ l x - (2:ℝ) • M G Δ l x i j) 0 := by
  have hd := ((hessian hc l hx (translation n j)).clm_apply (special_step hx i j)).fun_add
    ((specialCoefficient_step Δ x i j).fun_smul (step_state hc l hx j))

  have hs := (state_smooth hc l hx).isSymmSndFDerivAt (by simp)
  rw [step_zero, zero_smul, add_zero, hs (translation n j) (special x i), map_sub,
    map_smul, map_smul] at hd
  convert hd using 1 <;> try rfl
  unfold D M
  module

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
