module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Commutator
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Module

/-! Translation, special conformal and scale generators on an
antipodal shell. The two zeroth-order conformal terms cancel by
antipodal symmetry, leaving a common configuration derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace Shear

open Insertion.Radial (Space Good state state_smooth inner_state spin conformal_spin)
open Angle (Regular Isotropic Antipodal)
open Insertion

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ r : ℝ}

def shellGradient (G : ScalarStressKernel 2 (Fin 2)) (Δ r : ℝ) (x : Point 2) :
    Config 2 2 →L[ℝ] Space G Δ :=
  ∑ i : Fin 2, r ^ (2 * Δ) • fderiv ℝ (state G Δ ![i, i]) (endpoints r x)

def shellP (G : ScalarStressKernel 2 (Fin 2)) (Δ r : ℝ) (j : Fin 3) (x : Point 2) :
    Space G Δ :=
  shellGradient G Δ r x (Radial.translation 2 j)

def shellK (G : ScalarStressKernel 2 (Fin 2)) (Δ r : ℝ) (j : Fin 3) (x : Point 2) :
    Space G Δ :=
  shellGradient G Δ r x (Radial.special (endpoints r x) j)

def shellD (G : ScalarStressKernel 2 (Fin 2)) (Δ r : ℝ) (x : Point 2) : Space G Δ :=
  shellGradient G Δ r x (endpoints r x) + (2 * Δ) • shellState G Δ r x

theorem endpoints_fixed (r : ℝ) : ContDiff ℝ ∞ (endpoints r) :=
  endpoints_smooth.comp (contDiff_const.prodMk contDiff_id)

theorem shellGradient_regular (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) : Regular (shellGradient G Δ r) := by
  intro x hx
  unfold shellGradient
  refine ContDiffAt.sum fun i _ => ?_
  have hs := state_smooth hc ![i, i] (endpoints_good hr hr' x hx)
  have hf : ContDiffAt ℝ ∞ (fderiv ℝ (state G Δ ![i, i])) (endpoints r x) :=
    hs.fderiv_right (by simp)
  exact (hf.comp x (f := endpoints r) (endpoints_fixed r).contDiffAt).const_smul (r ^ (2 * Δ))

theorem shellP_regular (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) (j : Fin 3) : Regular (shellP G Δ r j) :=
  fun x hx => (shellGradient_regular hc hr hr' x hx).clm_apply contDiffAt_const

theorem shellD_regular (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) : Regular (shellD G Δ r) :=
  fun x hx => ((shellGradient_regular hc hr hr' x hx).clm_apply
    (endpoints_fixed r).contDiffAt).add
    ((contDiffAt_const (c := 2 * Δ)).smul (shellState_regular hc hr hr' x hx))

private theorem special_smooth (j : Fin 3) :
    ContDiff ℝ ∞ (fun p : Config 2 2 => Radial.special p j) := by
  refine contDiff_pi.mpr fun k => ?_
  simp only [Radial.special, radius_sq, dotProduct]
  fun_prop

theorem shellK_regular (hc : G.IsConformal (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) (j : Fin 3) : Regular (shellK G Δ r j) := by
  intro x hx
  exact (shellGradient_regular hc hr hr' x hx).clm_apply
    ((special_smooth j).comp (endpoints_fixed r)).contDiffAt

private theorem special_endpoints (hr : 0 < r) (j : Fin 3) (x : Point 2)
    (hx : radius x = 1) :
    Radial.special (endpoints r x) j =
      r ^ 2 • ((2 * x j) • (∑ k, x k • Radial.translation 2 k) - Radial.translation 2 j) := by
  have ht (i : Fin 2) : (∑ k, x k • Radial.translation 2 k) i = x := by
    funext l
    simp [Finset.sum_apply, Radial.translation, axis, Pi.single_apply]
  funext i
  rw [Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, ht]
  fin_cases i <;> simp only [Radial.special, endpoints, Fin.zero_eta, Fin.mk_one,
    cons_val_zero, cons_val_one, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    radius_neg, radius_smul hr.le, hx, Radial.translation] <;> module

theorem shell_lowering (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (hr : 0 < r) :
    Angle.Lowering (shellP G Δ r) (shellK G Δ r) r := by
  intro i x hx
  rw [shellK, special_endpoints hr i x hx, map_smul, map_sub, map_smul, map_sum]
  simp only [map_smul, shellP]

theorem shellGradient_apply (G : ScalarStressKernel 2 (Fin 2))
    (Δ r : ℝ) (x : Point 2) (v : Config 2 2) :
    shellGradient G Δ r x v =
      ∑ i : Fin 2, r ^ (2 * Δ) • fderiv ℝ (state G Δ ![i, i]) (endpoints r x) v := by
  simp only [shellGradient, _root_.sum_apply, _root_.smul_apply]

theorem shellP_eq (G : ScalarStressKernel 2 (Fin 2))
    (Δ r : ℝ) (j : Fin 3) (x : Point 2) :
    shellP G Δ r j x =
      ∑ i : Fin 2, r ^ (2 * Δ) • Radial.P G Δ ![i, i] (endpoints r x) j :=
  shellGradient_apply _ _ _ _ _

theorem shellK_eq (G : ScalarStressKernel 2 (Fin 2))
    (Δ r : ℝ) (j : Fin 3) (x : Point 2) :
    shellK G Δ r j x =
      ∑ i : Fin 2, r ^ (2 * Δ) • Radial.K G Δ ![i, i] (endpoints r x) j := by
  have he : Radial.specialCoefficient Δ (endpoints r x) j = 0 := by
    simp [Radial.specialCoefficient, endpoints, Fin.sum_univ_two]
  simp only [shellK, shellGradient_apply, Radial.K, he, zero_smul, add_zero]

theorem shellD_eq (G : ScalarStressKernel 2 (Fin 2))
    (Δ r : ℝ) (x : Point 2) :
    shellD G Δ r x =
      ∑ i : Fin 2, r ^ (2 * Δ) • Radial.D G Δ ![i, i] (endpoints r x) := by
  simp only [shellD, shellGradient_apply, shellState, Radial.D, smul_add, Finset.sum_add_distrib,
    Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
