module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Continuous
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Path.Basic
import Mathlib.Tactic

/-! The source along the chosen axis and the only part of the interaction
that can change under a site-dependent reflection of that axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flip

open FixedCenter.Large
open ExternalField (Profile action source)
open ExternalField.Decay (target)
open ShortArm.Flag (Bond axis bonds conn weight prob axis_of_mem)
open Cut (outer)
open scoped InnerProductSpace

variable {N : ℕ+} {Λ U : Finset Site} {D : Finset Bond} {s : ↥Λ → ℤˣ}
    {w : Profile N}

def energy (β : ℝ) (U : Finset Site) (t : Site → ℝ) : ℝ :=
  β * ∑ e ∈ bonds U, t e.1 * t (target e)

theorem strip (β : ℝ) (a : Fin N) (w : Profile N) (σ : Pattern N Λ) :
    action β Λ w 0 σ =
      action β Λ (Cut.strip a w) 0 σ + ∑ x : ↥Λ, w x.val a * (σ x).val a := by
  rw [action,action,add_assoc]
  congr 1
  rw [source,source,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase Finset.univ (fun j =>
      Cut.strip a w x.val j * (σ x).val j - (0 : Profile N) x.val j * (σ x).val j ^ 2)
      (Finset.mem_univ a)]
  simp only [Pi.zero_apply,zero_mul,sub_zero,Cut.strip,ite_true,zero_add]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1]

private theorem source_fixed (a : Fin N) (hw : ∀ x, w x a = 0)
    (s : ↥Λ → ℤˣ) (σ : Pattern N Λ) :
    source Λ w 0 (Sign.flip a s σ) = source Λ w 0 σ := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = a
  · simp [h, hw]
  rw [Sign.flip_other s σ x h]

private theorem inner_change (a : Fin N) (s : ↥Λ → ℤˣ) (σ : Pattern N Λ) (x y : ↥Λ) :
    ⟪(Sign.flip a s σ x).val, (Sign.flip a s σ y).val⟫_ℝ - ⟪(σ x).val, (σ y).val⟫_ℝ =
      (Sign.flip a s σ x).val a * (Sign.flip a s σ y).val a - (σ x).val a * (σ y).val a := by
  simp only [PiLp.inner_apply, Real.inner_apply, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single a]
  · intro j _ hj
    rw [Sign.flip_other s σ x hj, Sign.flip_other s σ y hj, sub_self]
  simp

theorem action_change (β : ℝ) (a : Fin N) (hw : ∀ x, w x a = 0)
    (s : ↥Λ → ℤˣ) (σ : Pattern N Λ) :
    action β Λ w 0 (Sign.flip a s σ) - action β Λ w 0 σ =
      energy β Λ (axis a (Sign.flip a s σ)) - energy β Λ (axis a σ) := by
  rw [action,action,source_fixed a hw,add_sub_add_right_eq_sub,energy,energy,
    ← mul_sub,← mul_sub,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  congr 1
  have h (τ : Pattern N Λ) (x : Site) : field Λ 0 τ x a = axis a τ x := by
    by_cases hx : x ∈ Λ <;> simp [field,axis,hx]
  rw [bonds,Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with he
  · obtain ⟨hx,hy⟩ := he
    change ⟪field Λ 0 _ e.1, field Λ 0 _ (target e)⟫_ℝ -
      ⟪field Λ 0 _ e.1, field Λ 0 _ (target e)⟫_ℝ = _
    simp only [← h,field,dite_eq_left hx,dite_eq_left hy]
    exact inner_change a s σ ⟨e.1,hx⟩ ⟨target e,hy⟩
  change ⟪field Λ 0 _ e.1, field Λ 0 _ (target e)⟫_ℝ -
    ⟪field Λ 0 _ e.1, field Λ 0 _ (target e)⟫_ℝ = _
  rcases not_and_or.mp he with hx | hy
  · simp [field,hx]
  simp [field,hy]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flip
end
