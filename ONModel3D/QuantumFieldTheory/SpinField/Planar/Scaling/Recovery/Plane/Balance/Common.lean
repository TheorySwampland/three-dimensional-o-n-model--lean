module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Minimum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A single common weight pays at most a prescribed exponential loss against any joint weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix

open Optimize (box G price positive)
open Heat (Faces uniform_faces)
open Filter Real
open scoped MatrixOrder

private theorem overhead {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r : ℝ in atTop,
      let c := exp (2*(η/680)*r)
      (4*c*c)^85 ≤ (3/4 : ℝ)^256 * exp (η*r) := by
  let a := (3/4 : ℝ)^256
  have ha : 0 < a := pow_pos (by norm_num) _
  have ht : Tendsto (fun r : ℝ => a * exp (η/2*r)) atTop atTop :=
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (half_pos hη))).const_mul_atTop ha
  filter_upwards [ht.eventually_ge_atTop (4^85)] with r hr
  intro c
  calc
    _ = 4^85 * exp (η/2*r) := by
      rw [mul_assoc,mul_pow]
      congr 1
      unfold c
      rw [← Real.exp_add,← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    _ ≤ a * exp (η/2*r) * exp (η/2*r) := mul_le_mul_of_nonneg_right hr (exp_pos _).le
    _ = _ := by
      rw [mul_assoc,← Real.exp_add,show η/2*r + η/2*r = η*r by ring]

set_option synthInstance.maxSize 512 in
/-- Choose the exponent and the minimum size before the Hilbert spaces. -/
theorem common_weight {η C M : ℝ} (hη : 0 < η) (hM : 0 < M) (hC : 8*M ≤ C) :
    ∃ s > (0:ℝ), ∀ᶠ r : ℝ in atTop,
      ∀ {I : Type} [Fintype I] [DecidableEq I] {P Q : Matrix (G I) (G I) ℝ},
        P.PosSemidef → Q.PosSemidef → P.trace = 1 → Q.trace = 1 →
        exp (-(M*r)) ≤ fidelity P Q →
        Faces P C r s (η/680) → Faces Q C r s (η/680) →
        ∃ h ∈ box I (M*r), Real.sqrt (price P h * price Q h⁻¹) ≤ exp (η*r) * fidelity P Q := by
  obtain ⟨s,hs,h⟩ := uniform_faces (show 0 < η/680 by positivity) hM hC
  refine ⟨s,hs,?_⟩
  filter_upwards [overhead hη,eventually_gt_atTop 0] with r hcost hr
  intro I _ _ P Q hp hq ht hu hf hP hQ
  obtain ⟨b,hb,he⟩ := constrained hp hq ht hu hM hr
    (show M ≤ 4*M by linarith) hf (h hr.le hp ht hP) (h hr.le hq hu hQ)
  refine ⟨b,hb,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (3/4 : ℝ)^256 from pow_pos (by norm_num) _)
  rw [← mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_right hcost (fidelity_nonneg P Q))

set_option synthInstance.maxSize 512 in
theorem compare_joint {η C M : ℝ} (hη : 0 < η) (hM : 0 < M) (hC : 8*M ≤ C) :
    ∃ s > (0:ℝ), ∀ᶠ r : ℝ in atTop,
      ∀ {I : Type} [Fintype I] [DecidableEq I] {P Q : Matrix (G I) (G I) ℝ},
        P.PosSemidef → Q.PosSemidef → P.trace = 1 → Q.trace = 1 →
        exp (-(M*r)) ≤ fidelity P Q →
        Faces P C r s (η/680) → Faces Q C r s (η/680) →
        ∃ h ∈ box I (M*r), ∀ J : Matrix (G I) (G I) ℝ, J.PosDef →
          Real.sqrt (price P h * price Q h⁻¹) ≤
            exp (η*r) * Real.sqrt ((P*J).trace * (Q*J⁻¹).trace) := by
  obtain ⟨s,hs,h⟩ := common_weight hη hM hC
  refine ⟨s,hs,h.mono fun r hr => ?_⟩
  intro I _ _ P Q hp hq ht hu hf hP hQ
  obtain ⟨b,hb,he⟩ := hr hp hq ht hu hf hP hQ
  exact ⟨b,hb,fun _ hJ => he.trans
    (mul_le_mul_of_nonneg_left (fidelity_le_joint hp hq ht hu hJ) (exp_pos _).le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
