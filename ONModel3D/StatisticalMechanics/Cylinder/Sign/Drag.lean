module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Step
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Route
import Mathlib.Tactic

/-! Adding a prescribed path to shift one endpoint of the pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

open Finset Function

def weight (x : I → ℝ) (S : Finset I) := ∏ i ∈ S, x i ^ 2

theorem weight_nonneg (x : I → ℝ) (S : Finset I) : 0 ≤ weight x S :=
  prod_nonneg fun _ _ => sq_nonneg _

theorem weight_le {x : I → ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (S : Finset I) :
    weight x S ≤ 1 := by
  have h : (∏ i ∈ S, x i ^ 2) ≤ ∏ _i ∈ S, (1 : ℝ) :=
    prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => pow_le_one₀ (hx i) (hx' i))
  simpa [weight] using h

theorem weight_anti {x : I → ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) {S U : Finset I} (h : U ⊆ S) :
    weight x S ≤ weight x U := by
  classical
  rw [weight, ← prod_sdiff h]
  exact mul_le_of_le_one_left (weight_nonneg _ _) (weight_le hx hx' _)

variable [Fintype I] [DecidableEq I] {A : I → I → ℝ} {c : I → ℝ}
variable {B β t : ℝ} {E : I → I → Prop} {x y : I → ℝ} {i k : I} {U : Finset I}

theorem Data.drag (d : Data A c B) (hβ : 0 ≤ β) (hE : ∀ i k, E i k → β ≤ A i k)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hy : 0 ≤ y) (hxy : y ≤ x) (p : Route E i k U) (hu : ∀ a ∈ U, y a ≤ t * x a) (j : I) :
    ((1 - t) * β) ^ U.card * weight x U * entry A c k j y ≤ entry A c i j x := by
  induction p generalizing x with
  | here i =>
    simpa [weight] using (entry_cone d.symm d.edge d.source i j).mono hy hxy
  | @cons i l k U e hi p ih =>
    have hx := hy.trans hxy
    let z := visit i t x
    have hz : 0 ≤ z := visit_nonneg i ht hx
    have hz' : z ≤ x := visit_le i ht' hx
    have hyz : y ≤ z := visit_ge i hxy (hu i (mem_insert_self _ _))
    have hh : ∀ a ∈ U, z a = x a := fun a ha => update_of_ne (ne_of_mem_of_not_mem ha hi) _ _
    have h₁ := ih hyz (fun a ha => by rw [hh a ha]; exact hu a (mem_insert_of_mem ha))
    have h₂ := d.step hβ (hE _ _ e) ht ht' hx hz hz' (by simp [z, visit]) j
    have he : weight z U = weight x U := prod_congr rfl fun a ha => by rw [hh a ha]
    rw [he] at h₁
    refine le_trans ?_ h₂
    have hg := mul_le_mul_of_nonneg_left h₁
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') hβ) (sq_nonneg (x i)))
    rw [card_insert_of_notMem hi, pow_succ, weight, prod_insert hi]
    unfold weight at hg
    linarith only [hg]

theorem Data.drag_scale (d : Data A c B) (hβ : 0 ≤ β) (hE : ∀ i k, E i k → β ≤ A i k)
    (ht : 0 ≤ t) (ht' : t ≤ 1) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hc : q ≤ (1-t)*β*t^2)
    (hx : 0 ≤ x) {z : I → ℝ} (hz : 0 ≤ z) (hyz : z ≤ y)
    (hxy : ∀ i, t * x i ≤ y i) (p : Route E i k U)
    {S : Finset I} (hU : U ⊆ S) (hu : ∀ a ∈ S, z a ≤ t * y a) (j : I) :
    q ^ S.card * weight x U * entry A c k j z ≤ entry A c i j y := by
  refine le_trans ?_ (d.drag hβ hE ht ht' hz hyz p (fun a ha => hu a (hU ha)) j)
  refine mul_le_mul_of_nonneg_right ?_ (entry_nonneg d.symm d.edge d.source _ _ _)
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hq hq' (card_le_card hU)) (weight_nonneg x U)).trans ?_
  rw [weight, weight, ← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun a _ => mul_nonneg hq (sq_nonneg _)) (fun a _ => ?_)
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_
  rw [mul_assoc _ (t^2), ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ht (hx a)) (hxy a) 2)
    (mul_nonneg (sub_nonneg.mpr ht') hβ)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
