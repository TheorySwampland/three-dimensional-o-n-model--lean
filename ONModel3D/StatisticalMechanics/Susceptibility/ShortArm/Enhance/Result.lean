module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Enhance.Bond
import Mathlib.Tactic

/-! Auxiliary spins are coupled only through their axial coordinates.
The transverse penalty is included in the site terms of the enlarged
graph. All constants and the original site fields are left unchanged. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary

open ExternalField
open ExternalField.Decay (action_eq graphAction admits_graphAction continuous_graphAction
  continuous_coord Internal tail head)
open LeeYang (Admits projection continuous_projection)

variable {N : ℕ+} {K : Type} [Fintype K] {β R : ℝ} {a : Fin N}
    {Λ : Finset Site} {w : Profile N} {J : K → ↥Λ → ℝ}

theorem continuous_lift (β : ℝ) (a : Fin N) (Λ : Finset Site) (w : Profile N)
    (J : K → ↥Λ → ℝ) (R : ℝ) : Continuous (lift β a Λ w J R) := by
  have hc : Continuous (ExternalField.action β Λ w 0) := by
    rw [action_eq]
    exact continuous_graphAction _ _ _ _ _
  have hf : Continuous fun σ : (↥Λ ⊕ K) → Spin N => σ ∘ Sum.inl :=
    continuous_pi fun i => continuous_apply _
  exact (hc.comp hf).add (continuous_finsetSum _ fun k _ =>
    (continuous_const.mul (continuous_finsetSum _ fun j _ => (continuous_coord (Sum.inr k : ↥Λ ⊕ K) j).pow 2)).add
      (((continuous_projection (J k) a).comp hf).mul (continuous_coord (Sum.inr k : ↥Λ ⊕ K) a)))

private theorem base (K : Type) [Fintype K] (Λ : Finset Site)
    (hβ : 0 ≤ β) (hw : ∀ x, w x a = 0) (hR : 0 ≤ R) :
    Admits a (fun σ : (↥Λ ⊕ K) → Spin N =>
      ExternalField.action β Λ w 0 (σ ∘ Sum.inl) + ∑ k, pin a R (σ (.inr k))) := by
  let W : ↥Λ ⊕ K → Fin N → ℝ := Sum.elim (fun x => w x.val) (fun _ _ => 0)
  let A : ↥Λ ⊕ K → Fin N → ℝ := Sum.elim (fun _ _ => 0)
    (fun _ j => if j = a then 0 else R)
  let u (e : Internal Λ) : ↥Λ ⊕ K := .inl (tail e)
  let v (e : Internal Λ) : ↥Λ ⊕ K := .inl (head e)
  have hW : ∀ x, W x a = 0 := by
    rintro (x | k)
    exacts [hw _,rfl]
  have hA : ∀ x j, 0 ≤ A x j := by
    rintro (x | k) j
    · exact le_rfl
    exact ite_nonneg le_rfl hR
  have ha : ∀ x, A x a = 0 := by rintro (x | k) <;> simp [A]
  convert admits_graphAction u v (J := fun _ => β) (fun _ => hβ) hW hA ha using 1
  funext σ
  have he (k : K) : (∑ j, (W (.inr k) j * (σ (.inr k)).val j -
      A (.inr k) j * (σ (.inr k)).val j ^ 2)) = pin a R (σ (.inr k)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    simp only [W,A,Sum.elim_inr,zero_mul,ite_true,sub_self,zero_add,pin,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj),zero_sub,neg_mul]
  rw [action_eq]
  simp only [graphAction,Fintype.sum_sum_type,he,← add_assoc]
  rfl

theorem admits (hβ : 0 ≤ β) (hw : ∀ x, w x a = 0) (hJ : ∀ k i, 0 ≤ J k i)
    (hR : 0 ≤ R) : Admits a (lift β a Λ w J R) := by
  have he := Enhance.links (base K Λ hβ hw hR) (Finset.univ : Finset (K × ↥Λ))
    (fun e => .inl e.2) (fun e => .inr e.1) (J := fun e => J e.1 e.2) (fun _ => hJ _ _)
  convert he using 1
  funext σ
  simp only [lift,Finset.sum_add_distrib,projection,Finset.sum_mul,Fintype.sum_prod_type,
    Function.comp_apply,add_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary
