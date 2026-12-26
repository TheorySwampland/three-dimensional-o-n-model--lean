module

public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Product

/-! Conjugation of one transverse generator through a different
coordinate plane. Only two terms of the orthogonal transform survive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {ρ c C B ε : ℝ}

open scoped NNReal

variable {v : ℝ≥0} {K t : ℝ}

variable {i j : Axis N}

theorem other_row (h : i ≠ j) (θ : ℝ) (F : Fin N → Module.End ℂ (Carrier d)) :
    (∑ b, (Casimir.rot j.property.ne θ).val i b • F b) = F i := by
  have hi : (i : Fin N) ≠ 0 := i.property.ne'
  have hj : (i : Fin N) ≠ j := fun he => h (Subtype.ext he)
  simp [Casimir.rot_val, plane, hi, hj, ite_smul]

theorem initial_row (j : Axis N) (θ : ℝ) (F : Fin N → Module.End ℂ (Carrier d)) :
    (∑ a, (Casimir.rot j.property.ne θ).val 0 a • F a) =
      Real.cos θ • F 0 - Real.sin θ • F j := by
  have he (a : Fin N) : (Casimir.rot j.property.ne θ).val 0 a =
      (if a = 0 then Real.cos θ else 0) - (if a = j then Real.sin θ else 0) := by
    have hj := j.property.ne
    by_cases ha : a = 0
    · subst a; simp [Casimir.rot_val, plane, hj]
    by_cases hb : a = j
    · subst a; simp [Casimir.rot_val, plane, hj, ha]
    simp [Casimir.rot_val, plane, hj, ha, hb, Ne.symm ha]
  simp only [he, sub_smul, ite_smul, zero_smul, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

theorem transport (hR : IsType R) (h : i ≠ j) (θ : ℝ) :
    let g := Casimir.rot j.property.ne θ
    Casimir.D hR 0 i * R g =
      R g * (Real.cos θ • Casimir.D hR 0 i - Real.sin θ • Casimir.D hR j i) := by
  let g := Casimir.rot j.property.ne θ
  have he := Casimir.transform hR g 0 i
  have hh (a : Fin N) := other_row h θ (Casimir.D hR a)
  change ∀ a, ∑ b, g.val i b • Casimir.D hR a b = Casimir.D hR a i at hh
  simp_rw [hh] at he
  rw [initial_row j θ (fun a => Casimir.D hR a i)] at he
  dsimp only
  rw [← he, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

theorem wave_transport (hR : IsType R) (L : ℕ+) (h : i ≠ j) (x : ℝ) :
    let θ := x / Real.sqrt L.val
    Y hR L 0 i * wave R L j x = wave R L j x *
      (Real.cos θ • Y hR L 0 i - Real.sin θ • Y hR L j i) := by
  let θ := x / Real.sqrt L.val
  let A := LinearMap.toContinuousLinearMap (Casimir.D hR 0 i)
  let B := LinearMap.toContinuousLinearMap (Casimir.D hR j i)
  have he : A * wave R L j x = wave R L j x * (Real.cos θ • A - Real.sin θ • B) :=
    ContinuousLinearMap.ext fun z => LinearMap.congr_fun (transport hR h θ) z
  change (Real.sqrt L.val)⁻¹ • A * wave R L j x = wave R L j x *
    (Real.cos θ • ((Real.sqrt L.val)⁻¹ • A) - Real.sin θ • ((Real.sqrt L.val)⁻¹ • B))
  rw [op_smul_mul, he, smul_comm (Real.cos θ), smul_comm (Real.sin θ), ← op_mul_smul,
    smul_sub (Real.sqrt L.val)⁻¹ (Real.cos θ • A) (Real.sin θ • B)]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor
end
