module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Projection
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.TransverseLower
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! A symmetric covariance form invariant under the stabilizer of a unit
spin has one transverse coefficient and one longitudinal coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open scoped InnerProductSpace

variable {N : ℕ+}

theorem exists_axialForm (hN : 2 ≤ N.val) (e : Spin N)
    (A : LinearMap.BilinForm ℝ (SpinSpace N)) (hs : A.IsSymm)
    (h : ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, U e.val = e.val → ∀ b, A (U b) (U b) = A b b) :
    ∃ α : ℝ, ∀ b c : SpinSpace N, A b c =
      α * ⟪transverse e b,transverse e c⟫_ℝ + A e.val e.val * (⟪b,e.val⟫_ℝ * ⟪e.val,c⟫_ℝ) := by
  obtain ⟨v,hv,hve⟩ := exists_unit_transverse hN e
  have hv0 : ⟪e.val,v⟫_ℝ = 0 := by rw [← hve,inner_transverse]
  have horbit (x y : SpinSpace N) (hn : ‖x‖ = ‖y‖) (hp : ⟪e.val,x⟫_ℝ = ⟪e.val,y⟫_ℝ) :
      A x x = A y y := by
    let U := (Submodule.span ℝ ({x-y} : Set (SpinSpace N)))ᗮ.reflection
    have hu : U e.val = e.val := by
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,hp,sub_self]
    have hxy : U x = y := Submodule.reflection_sub hn
    rw [← h U hu x,hxy]
  have hdiag (b : SpinSpace N) :
      A b b = A v v * ⟪transverse e b,transverse e b⟫_ℝ + A e.val e.val * ⟪e.val,b⟫_ℝ ^ 2 := by
    have hz : ⟪transverse e b,e.val⟫_ℝ = 0 := (real_inner_comm _ _).trans (inner_transverse e b)
    have hcross : A e.val (transverse e b) = 0 := by
      have hm := horbit _ _ (norm_sub_eq_norm_add hz) (by
        rw [inner_sub_right,inner_add_right,inner_transverse,sub_zero,add_zero])
      simp only [map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,
        hs.eq (transverse e b) e.val] at hm
      linarith
    have ht : A (transverse e b) (transverse e b) = A v v * ⟪transverse e b,transverse e b⟫_ℝ := by
      rw [horbit (transverse e b) (‖transverse e b‖ • v)
        (by rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),hv,mul_one])
        (by rw [inner_transverse,real_inner_smul_right,hv0,mul_zero])]
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,real_inner_self_eq_norm_sq]
      ring
    calc
      A b b = A (transverse e b + ⟪e.val,b⟫_ℝ • e.val)
          (transverse e b + ⟪e.val,b⟫_ℝ • e.val) := by rw [transverse_apply,sub_add_cancel]
      _ = _ := by
        simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
          hs.eq (transverse e b) e.val,hcross,ht]
        ring
  refine ⟨A v v,fun b c => ?_⟩
  rw [hs.polarization,hdiag (b+c),hdiag b,hdiag c]
  simp only [map_add,inner_add_left,inner_add_right,
    real_inner_comm (transverse e b) (transverse e c),real_inner_comm e.val b]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
