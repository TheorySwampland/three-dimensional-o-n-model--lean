module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Clipped
public import ONModel3D.StatisticalMechanics.Cylinder.High.Small

/-! A tilt by forty-five degrees. Both coordinates read the same positive
field. Their marked difference is exactly the transverse magnetic source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open Filter High Stiffness Stiffness.Mark
open LeeYang (mean)
open scoped InnerProductSpace

variable {N L b d : ℕ+}
variable {J : Torus L b d → Torus L b d → ℝ} {H : Torus L b d → SpinSpace N} {E : Axes N}
    {A B S U : Finset (Torus L b d)} {i j : Torus L b d} {r t u C D X P M : ℝ}
variable {h β : ℝ} {k : Fin N}
open Direction (north)
open Stiffness.Slab (torusKernel)

structure Rotated (E : Axes N) (k : Fin N) : Prop where
  transverse : k ≠ 0
  left : ∀ z : SpinSpace N, ⟪E.p,z⟫_ℝ = (z 0 - z k) / Real.sqrt 2
  right : ∀ z : SpinSpace N, ⟪E.q,z⟫_ℝ = (z 0 + z k) / Real.sqrt 2

abbrev coord (k : Fin N) : SpinSpace N := EuclideanSpace.single k 1

theorem coord_apply (k : Fin N) (z : SpinSpace N) : ⟪coord k,z⟫_ℝ = z k := by
  simp [coord,EuclideanSpace.inner_single_left]

theorem coord_norm (k : Fin N) : ‖coord k‖ = 1 := by simp [coord]

theorem rotated (hk : k ≠ 0) : ∃ E : Axes N, Rotated E k := by
  let p := (Real.sqrt 2)⁻¹ • (coord 0 - coord k)
  let q := (Real.sqrt 2)⁻¹ • (coord 0 + coord k)
  have hp (z : SpinSpace N) : ⟪p,z⟫_ℝ = (z 0 - z k) / Real.sqrt 2 := by
    unfold p
    rw [real_inner_smul_left,inner_sub_left,coord_apply,coord_apply,
      div_eq_mul_inv,mul_comm]
  have hq (z : SpinSpace N) : ⟪q,z⟫_ℝ = (z 0 + z k) / Real.sqrt 2 := by
    unfold q
    rw [real_inner_smul_left,inner_add_left,coord_apply,coord_apply,
      div_eq_mul_inv,mul_comm]
  have h₁ : ⟪coord (N:=N) 0,coord 0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,coord_norm,one_pow]
  have h₂ : ⟪coord k,coord k⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,coord_norm,one_pow]
  have h₃ : ⟪coord k,coord 0⟫_ℝ = 0 := by rw [coord_apply]; simp [coord,hk]
  have h₄ := (real_inner_comm (coord k) (coord 0)).trans h₃
  have hu (z : SpinSpace N) (hz : ⟪z,z⟫_ℝ = 1) : ‖z‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hz
    nlinarith only [hz,norm_nonneg z]
  have he : (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * 2) = 1 := by
    field_simp
    norm_num
  refine ⟨⟨p,q,hu _ ?_,hu _ ?_,?_⟩,hk,hp,hq⟩
  · simp only [p,real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,
      h₁,h₂,h₃,h₄]
    convert he using 1
    ring
  · simp only [q,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
      h₁,h₂,h₃,h₄]
    convert he using 1
    ring
  · simp only [p,q,real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_add_right,
      h₁,h₂,h₃,h₄]
    ring

namespace Rotated

variable (e : Rotated E k)

include e

theorem angles : (1:ℝ)/2 ≤ ⟪E.p,(north N).val⟫_ℝ ∧ (1:ℝ)/2 ≤ ⟪E.q,(north N).val⟫_ℝ := by
  simp [e.left,e.right,Direction.north_apply,e.transverse]
  apply inv_anti₀ (by positivity : 0 < Real.sqrt 2)
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem field_values (L b d : ℕ+) (h : ℝ) :
    along E.p (High.field N L b d h) = (fun _ => h / Real.sqrt 2) ∧
    along E.q (High.field N L b d h) = (fun _ => h / Real.sqrt 2) := by
  constructor <;> funext i <;>
    simp [along,High.field,e.left,e.right,Direction.north_apply,e.transverse]

theorem eval (A : Finset (Torus L b d)) (σ : Torus L b d → Spin N) (h : ℝ) :
    beam E h A σ = ∑ i ∈ A, h * (σ i).val k := by
  unfold beam source mark
  simp only [ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [component,component,along,along,e.left,e.right]
  unfold vectors
  field_simp
  ring_nf
  norm_num

theorem probe (hh : 0 ≤ h) (hh' : h ≤ 1) (hm : (Fintype.card (Torus L b d):ℝ) ≤ M)
    (A : Finset (Torus L b d)) :
    Probe (High.field N L b d h) E (mark h A) A M := by
  obtain ⟨hp,hq⟩ := e.field_values L b d h
  refine ⟨⟨hp.trans hq.symm,fun i => ?_,fun i => ?_⟩,fun i hi => ite_eq_right hi,fun σ => ?_⟩
  · unfold mark
    split <;> positivity
  · rw [hp]
    unfold mark
    split
    · exact le_rfl
    · positivity
  · change |beam E h A σ| ≤ _
    rw [e.eval]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| le_trans (b := ∑ _i ∈ A, (1:ℝ)) ?_ ?_
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_of_nonneg hh,← coord_apply]
      exact (mul_le_of_le_one_left (abs_nonneg _) hh').trans (axis_le (coord_norm k) i σ)
    · simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
      exact (Nat.cast_le.mpr (Finset.card_le_univ A)).trans hm

end Rotated

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
