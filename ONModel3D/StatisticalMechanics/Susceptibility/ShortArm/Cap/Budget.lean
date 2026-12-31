module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Definition
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Energy.Cosh
import Mathlib.Tactic

/-! A volume bound on the entire action before the wall is added.
The free exterior signs cost at most the sum of their couplings, even
if arbitrarily many of them are present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cap

open ExternalField (Profile axial)
open ExternalField.Decay (Internal tail head abs_coord_le action_eq graphAction)
open LayerBridge.Capacity (exchange abs_projection_le)
open scoped InnerProductSpace

variable {N : ℕ+} {r : ℕ} {K : Type} [Fintype K] {β h : ℝ} {j : Fin N}
  {w : Profile N} {J : K → ↥(box r) → ℝ}

def budget (N : ℕ+) (β h : ℝ) := 9*β + (N.val:ℝ) * (6*β + |h|)

theorem budget_nonneg (N : ℕ+) (hβ : 0 < β) (h : ℝ) : 0 ≤ budget N β h := by
  unfold budget
  positivity

private theorem internal_card (Λ : Finset Site) :
    (Fintype.card (Internal Λ) : ℝ) ≤ (Λ.card:ℝ) * 3 := by
  let f : Internal Λ → ↥Λ × Fin 3 := fun e => (tail e, e.val.2)
  have hf : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (Prod.ext (congrArg (fun z => z.1.val) hxy)
      (congrArg (fun z : ↥Λ × Fin 3 => z.2) hxy))
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe Λ] at hc
  exact_mod_cast hc

private theorem bonds (hβ : 0 < β) (Λ : Finset Site) (σ : Pattern N Λ) :
    |exchange (tail (Λ := Λ)) head (fun _ => β) σ| ≤ Λ.card * (3 * β) := by
  unfold exchange
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ => β) fun e _ => ?_).trans ?_)
  · rw [abs_mul, abs_of_pos hβ]
    refine mul_le_of_le_one_right hβ.le ((abs_real_inner_le_norm _ _).trans_eq ?_)
    rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (internal_card Λ) hβ.le

private theorem field_cost (hw : Clamp.Data β j h r w J) (σ : Pattern N (box r)) :
    |∑ i : ↥(box r), ∑ k, w i.val k * (σ i).val k| ≤
      (box r).card * ((N.val:ℝ) * (6*β + |h|)) := by
  have hp (i : ↥(box r)) (k : Fin N) : |w i.val k| ≤ 6*β + |h| := by
    have hb : |axial j h i.val k| ≤ |h| := by
      unfold axial
      split <;> simp
    have ht := abs_sub_le (w i.val k) (axial j h i.val k) 0
    rw [sub_zero,sub_zero] at ht
    exact ht.trans (add_le_add (hw.field i.val i.property k) hb)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Fintype.card_coe, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 6*β + |h|) fun k _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_coord_le i k σ)).trans (hp i k)

private theorem exterior (hw : Clamp.Data β j h r w J) (a : Fin N)
    (σ : Pattern N (box r)) : |Wire.extra a J σ| ≤ (box r).card * (6*β) := by
  unfold Wire.extra
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun k => ∑ i, J k i) fun k _ => ?_).trans ?_)
  · have hl := Clamp.Energy.logcosh (LeeYang.projection (J k) a σ) 0
    rw [Real.cosh_zero, Real.log_one, sub_zero, sub_zero] at hl
    refine hl.trans ((abs_projection_le _ _ _).trans_eq ?_)
    exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (hw.nonneg k i)
  rw [Finset.sum_comm, ← Fintype.card_coe, ← Finset.card_univ, ← nsmul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => hw.bound i

theorem action_bound (hβ : 0 < β) (hw : Clamp.Data β j h r w J) (a : Fin N)
    (σ : Pattern N (box r)) :
    |Wire.action β a (box r) w J σ| ≤ (box r).card * budget N β h := by
  rw [Wire.action, action_eq, graphAction]
  simp only [Pi.zero_apply, zero_mul, sub_zero]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (bonds hβ _ σ) (field_cost hw σ))) (exterior hw a σ)).trans_eq ?_)
  unfold budget
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cap
end
