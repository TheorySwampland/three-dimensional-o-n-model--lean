module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Internal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A rotation in two distinct internal coordinate directions. The angle
is chosen so that the derivative of the first reading is the second. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {i j : Fin N}

def planeTurn (i j : Fin N) (s : ℝ) : SpinSpace N →ₗ[ℝ] SpinSpace N where
  toFun v := WithLp.toLp 2 fun k =>
    if k = i then Real.cos s * v i + Real.sin s * v j
    else if k = j then Real.cos s * v j - Real.sin s * v i
    else v k
  map_add' x y := by
    ext k
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c v := by
    ext k
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

private theorem norm_sq_split (h : i ≠ j) (v : SpinSpace N) :
    ‖v‖^2 = (v i)^2 + (v j)^2 + ∑ k ∈ (Finset.univ.erase i).erase j, (v k)^2 := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ hj]
  ring

theorem norm_planeTurn (h : i ≠ j) (s : ℝ) (v : SpinSpace N) :
    ‖planeTurn i j s v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_split h, norm_sq_split h]
  congr 1
  · simp only [planeTurn, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, ite_true,
      ite_eq_right h.symm]
    linear_combination ((v i)^2 + (v j)^2) * Real.sin_sq_add_cos_sq s
  · apply Finset.sum_congr rfl
    intro k hk
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkj := (Finset.mem_erase.mp hk).1
    simp [planeTurn, hki, hkj]

/-- Rotate two indicated components and leave their orthogonal complement fixed. -/
def planeRotation (h : i ≠ j) (s : ℝ) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
  let L : SpinSpace N →ₗᵢ[ℝ] SpinSpace N := ⟨planeTurn i j s, norm_planeTurn h s⟩
  L.toLinearIsometryEquiv rfl

theorem planeRotation_first (h : i ≠ j) (s : ℝ) (v : SpinSpace N) :
    planeRotation h s v i = Real.cos s * v i + Real.sin s * v j := by
  change planeTurn i j s v i = _
  simp [planeTurn]

theorem planeRotation_second (h : i ≠ j) (s : ℝ) (v : SpinSpace N) :
    planeRotation h s v j = Real.cos s * v j - Real.sin s * v i := by
  change planeTurn i j s v j = _
  simp [planeTurn, h.symm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
