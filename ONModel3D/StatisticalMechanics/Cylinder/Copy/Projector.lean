module

public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Character
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

/-! Fourier projectors for any linear action of the transverse square.
The projectors are algebraic and require no norm on the module. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

open Module Finset

variable {L : ℕ+} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (U : Square L → Module.End ℂ M)

def pick (k : Square L) : Module.End ℂ M :=
  (Fintype.card (Square L) : ℂ)⁻¹ • ∑ y, phase k (-y) • U y

theorem pick_apply (k : Square L) (x : M) :
    pick U k x = (Fintype.card (Square L) : ℂ)⁻¹ • ∑ y, phase k (-y) • U y x := by
  simp only [pick,LinearMap.smul_apply,LinearMap.sum_apply]

theorem square_ne_zero (L : ℕ+) : (Fintype.card (Square L) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem sum_pick (h₀ : ∀ x, U 0 x = x) (x : M) : ∑ k, pick U k x = x := by
  simp only [pick_apply,← smul_sum]
  rw [sum_comm]
  simp only [← sum_smul,sum_phase_left,neg_eq_zero,ite_smul,zero_smul,
    sum_ite_eq',mem_univ,ite_true,h₀,inv_smul_smul₀ (square_ne_zero L)]

theorem pick_of_eigen {x : M} {j : Square L} (h : ∀ y, U y x = phase j y • x)
    (k : Square L) : pick U k x = if k = j then x else 0 := by
  simp only [pick_apply,h,smul_smul,← sum_smul,sum_phase_mul]
  split <;> simp

theorem pick_eigen (h : ∀ y z x, U y (U z x) = U (y+z) x)
    (k : Square L) (x : M) (z : Square L) : U z (pick U k x) = phase k z • pick U k x := by
  rw [pick_apply,map_smul,smul_comm (phase k z)]
  congr 1
  rw [map_sum,smul_sum]
  apply Fintype.sum_equiv (Equiv.addLeft z)
  intro y
  rw [map_smul,h,smul_smul,← AddChar.map_add_eq_mul]
  change phase k (-y) • U (z + y) x = phase k (z + -(z + y)) • U (z + y) x
  rw [show z + -(z+y) = -y by abel]

theorem independent_modes (P : Square L → Submodule ℂ M)
    (hp : ∀ j x, x ∈ P j → ∀ y, U y x = phase j y • x) : iSupIndep P := by
  rw [iSupIndep_def]
  intro i
  have h : (⨆ j, ⨆ (_ : j ≠ i), P j) ≤ LinearMap.ker (pick U i) := by
    refine iSup_le fun j => iSup_le fun hj x hx => ?_
    rw [LinearMap.mem_ker,pick_of_eigen U (hp j x hx),ite_eq_right (Ne.symm hj)]
  refine Submodule.disjoint_def.mpr fun x hx hx' => ?_
  have he := LinearMap.mem_ker.mp (h hx')
  rwa [pick_of_eigen U (hp i x hx),ite_eq_left rfl] at he

theorem projection {k : Square L} (P : Submodule ℂ M)
    (h : ∀ y z x, U y (U z x) = U (y+z) x)
    (hp : ∀ x, x ∈ P ↔ ∀ y, U y x = phase k y • x) :
    LinearMap.IsProj P (pick U k) := by
  refine ⟨fun x => (hp _).mpr (pick_eigen U h k x), fun x hx => ?_⟩
  rw [pick_of_eigen U ((hp x).mp hx),ite_eq_left rfl]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end
