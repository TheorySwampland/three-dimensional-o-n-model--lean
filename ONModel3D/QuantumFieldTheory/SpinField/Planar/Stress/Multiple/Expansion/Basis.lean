module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Mode
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Linarith

/-! Orthogonal diagonalization of any finite-dimensional backward
band. The scale exponents are attached to a common basis, independent
of the vector being expanded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology RealInnerProductSpace NNReal

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t s p : ℝ}
    {E : Submodule ℝ (Space G Δ)} {x : Space G Δ}

open Real (exp exp_pos log)

theorem eigenvalue_bounds (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hx : x ∈ Band G Δ p) (hu : ‖x‖ = 1) {b : ℝ}
    (he : flow G Δ (exp (-1)) x = b • x) : exp (-p) ≤ b ∧ b ≤ 1 := by
  have ht := time_radius zero_le_one
  have hn := flow_nonneg hc hb ht x
  rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hn
  have hs := flow_contract hc hb ht x
  rw [he, norm_smul, hu, Real.norm_of_nonneg hn, mul_one] at hs
  refine ⟨?_, hs⟩
  have hv := band_estimate hc hb hx ht x
  rw [he, norm_smul, real_inner_self_eq_norm_sq, hu, Real.norm_of_nonneg hn, one_pow,
    abs_one, one_mul, mul_one, Real.rpow_def_of_pos (exp_pos _), Real.log_exp,
    show (-1 : ℝ) * -p = p by ring] at hv
  rwa [Real.exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), mul_comm b]

abbrev Index (G : ScalarStressKernel 2 (Fin 2)) (Δ p : ℝ) := Fin (Module.finrank ℝ (Band G Δ p))

structure Modes (G : ScalarStressKernel 2 (Fin 2)) (Δ p : ℝ) where
  basis : OrthonormalBasis (Index G Δ p) ℝ (Band G Δ p)
  degree : Index G Δ p → ℝ
  range : ∀ i, degree i ∈ Set.Icc 0 p
  law : ∀ i, Mode G Δ (degree i) (basis i).val

def modes (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hf : FiniteDimensional ℝ (Band G Δ p)) : Modes G Δ p := by
  let a := flow G Δ (exp (-1))
  have ht := time_radius zero_le_one
  let A : Module.End ℝ (Band G Δ p) := a.toLinearMap.restrict (band_invariant hc hb ht p)
  have ha : A.IsSymmetric := fun v w => flow_symm hc hb ht v.val w.val
  let e := ha.eigenvectorBasis rfl
  let b := ha.eigenvalues rfl
  have he (i : Index G Δ p) : a (e i).val = b i • (e i).val :=
    congrArg Subtype.val (ha.apply_eigenvectorBasis rfl i)
  have hw (i : Index G Δ p) := eigenvalue_bounds hc hb (e i).property (e.orthonormal.1 i) (he i)
  have hp (i : Index G Δ p) : 0 < b i := (exp_pos _).trans_le (hw i).1
  refine ⟨e, fun i => -log (b i), ?_, ?_⟩
  · intro i
    refine ⟨neg_nonneg.mpr (Real.log_nonpos (hp i).le (hw i).2), ?_⟩
    have h := Real.log_le_log (exp_pos _) (hw i).1
    rw [Real.log_exp] at h
    exact neg_le.mp h
  · intro i
    apply mode_of_one hc hb
    rw [neg_neg, Real.exp_log (hp i)]
    exact he i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
