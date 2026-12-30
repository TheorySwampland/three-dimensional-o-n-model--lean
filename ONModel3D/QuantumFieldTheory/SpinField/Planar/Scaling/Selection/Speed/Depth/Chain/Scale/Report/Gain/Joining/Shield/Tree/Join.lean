module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Rate
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

/-! Joining two sets of witnesses. Disjoint first
leaves add their exponents. Disjoint pools of second tasks allow
the numbers of actual disclosures to be added. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree

open Finset
open Sweep (Witness State exposed cost)
open scoped Classical

variable {T : Type} {u v w : Witness T} {A B : Finset (Witness T)}
    {s : State T} {K : ℕ} {ρ D : ℝ}

def merge (u v : Witness T) : Witness T :=
  ⟨u.low ∪ v.low,u.high ∪ v.high,u.groups + v.groups⟩

def join (A B : Finset (Witness T)) :=
  (A ×ˢ B).image fun t => merge t.1 t.2

theorem mem_join :
    w ∈ join A B ↔ ∃ u ∈ A, ∃ v ∈ B, merge u v = w := by
  simp only [join,mem_image,Prod.exists,mem_product]
  constructor
  · rintro ⟨u,v,⟨hu,hv⟩,he⟩
    exact ⟨u,hu,v,hv,he⟩
  rintro ⟨u,hu,v,hv,he⟩
  exact ⟨u,v,⟨hu,hv⟩,he⟩

theorem merge_tips (h : Disjoint u.low v.low) :
    (merge u v).tips = u.tips + v.tips := by
  simp only [merge,Witness.tips,card_union_of_disjoint h]
  omega

theorem merge_found (h : Disjoint u.high v.high)
    (hu : u.Found K s) (hv : v.Found K s) : (merge u v).Found K s := by
  constructor
  · exact fun i hi => (mem_union.mp hi).elim (hu.1 i) (hv.1 i)
  have hd : Disjoint (u.high.filter fun i => exposed (s i))
      (v.high.filter fun i => exposed (s i)) := h.mono (filter_subset _ _) (filter_subset _ _)
  simp only [merge,Nat.mul_add,filter_union,card_union_of_disjoint hd]
  exact Nat.add_le_add hu.2 hv.2

theorem merge_limited (h : Disjoint u.low v.low)
    (hu : (u.high.card:ℝ) ≤ D*u.tips) (hv : (v.high.card:ℝ) ≤ D*v.tips) :
    ((merge u v).high.card:ℝ) ≤ D*(merge u v).tips := by
  rw [merge_tips h,Nat.cast_add,mul_add]
  refine le_trans ?_ (add_le_add hu hv)
  exact_mod_cast card_union_le u.high v.high

theorem cost_join (hρ : 0 ≤ ρ)
    (h : ∀ u ∈ A, ∀ v ∈ B, Disjoint u.low v.low) :
    cost (join A B) ρ ≤ cost A ρ * cost B ρ := by
  refine (Sweep.image_cost (p := fun w : Witness T => ρ^w.tips)
    (fun _ => pow_nonneg hρ _) (A ×ˢ B) fun t => merge t.1 t.2).trans_eq ?_
  rw [sum_product,cost,cost,sum_mul]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum]
  exact sum_congr rfl fun v hv => by rw [merge_tips (h u hu v hv),pow_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree
end
