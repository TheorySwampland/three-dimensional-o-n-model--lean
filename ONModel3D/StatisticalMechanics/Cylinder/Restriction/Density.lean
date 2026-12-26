module

public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Definition
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! In finite dimension the matrix coefficients separate all operators.
Schur's lemma and Jacobson density yield the algebraic form of
the Fourier inversion step for an irreducible internal type. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction

open scoped InnerProductSpace

open scoped MonoidAlgebra

variable {N d : ℕ+} {R : Action N d}
  {A B C D : Module.End ℂ (Carrier d)}

theorem algebra_surjective (hR : IsType R) : Function.Surjective R.asAlgebraHom := by
  have : R.IsIrreducible := hR.1
  let T := Module.End ℂ[GroupO N] R.asModule
  have : Module.Finite T R.asModule :=
    Module.Finite.of_restrictScalars_finite ℂ T R.asModule
  intro F
  let L := R.asModuleEquiv.symm.conj F
  let L' : Module.End T R.asModule :=
    { toFun := L
      map_add' := map_add L
      map_smul' := by
        intro A x
        obtain ⟨a,rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ).2 A
        exact map_smul L a x }
  obtain ⟨w,hw⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective L'
  refine ⟨w,LinearMap.ext fun x => ?_⟩
  have he : w • R.asModuleEquiv.symm x = L (R.asModuleEquiv.symm x) :=
    LinearMap.congr_fun hw (R.asModuleEquiv.symm x)
  simpa only [L, LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_apply,
    LinearEquiv.coe_coe, R.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply] using
    congrArg R.asModuleEquiv he

theorem end_induction (hR : IsType R) (P : Module.End ℂ (Carrier d) → Prop)
    (h0 : P 0) (ha : ∀ x y, P x → P y → P (x+y)) (hs : ∀ g (c : ℂ), P (c • R g))
    (A : Module.End ℂ (Carrier d)) : P A := by
  obtain ⟨w,rfl⟩ := algebra_surjective hR A
  induction w using MonoidAlgebra.induction_linear with
  | zero => rwa [map_zero]
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy
  | single g c => rw [Representation.asAlgebraHom_single]; exact hs g c

theorem trace_rank (A : Module.End ℂ (Carrier d)) (x : Carrier d) (f : Carrier d →ₗ[ℂ] ℂ) :
    LinearMap.trace ℂ _ (A * f.smulRight x) = f (A x) := by
  have he : A * f.smulRight x = f.smulRight (A x) := by
    ext y
    simp only [mul_apply_eq_comp, LinearMap.smulRight_apply, map_smul]
  rw [he, LinearMap.trace_smulRight]

theorem trace_ext (hR : IsType R)
    (h : ∀ g, LinearMap.trace ℂ _ (A * R g) = LinearMap.trace ℂ _ (B * R g)) : A = B := by
  have he : ∀ Z, LinearMap.trace ℂ _ (A * Z) = LinearMap.trace ℂ _ (B * Z) := by
    apply end_induction hR
    · simp
    · intro X Y hX hY
      rw [mul_add, mul_add, map_add, map_add, hX, hY]
    · intro g c
      rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul, h g]
  ext x i
  let f : Carrier d →ₗ[ℂ] ℂ := (PiLp.proj 2 (fun _ : Fin d => ℂ) i).toLinearMap
  exact (trace_rank A x f).symm.trans ((he (f.smulRight x)).trans (trace_rank B x f))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction
end
