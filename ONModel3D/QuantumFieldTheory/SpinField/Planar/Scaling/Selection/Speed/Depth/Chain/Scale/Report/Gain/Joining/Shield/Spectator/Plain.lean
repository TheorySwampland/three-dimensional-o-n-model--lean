module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Algebra
import Mathlib.Tactic.Positivity

/-! A branch which does not contain the marked observation has one common bounded replacement for every choice of its value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {P Q : Set Site} {X Y U V Z : Observable}
    {K M L N : ℝ}

variable {I : Type} {f g v : I → Observable}

def Plain (ν : ProbabilityMeasure Ω) (P : Set Site) (f : I → Observable) (K : ℝ) :=
  ∃ Y : Observable, (∀ σ, |Y σ| ≤ K) ∧ ∀ i, Exchange ν P (f i) Y

namespace Plain

theorem bound (h : Plain ν P f K) : 0 ≤ K := by
  obtain ⟨Y,hy,_⟩ := h
  exact (abs_nonneg _).trans (hy (Stress.Fixed.exterior 0))

theorem mono (h : Plain ν P f K) (hp : P ⊆ Q) (hk : K ≤ L) :
    Plain ν Q f L := by
  obtain ⟨Y,hy,he⟩ := h
  exact ⟨Y,fun σ => (hy σ).trans hk,fun i => (he i).mono hp⟩

theorem one : Plain ν P (fun _ : I => 1) 1 :=
  ⟨1,fun _ => abs_one.le,fun _ => .refl (.of_continuous continuous_const) (fun _ _ _ => rfl)⟩

theorem mul (h : Plain ν P f K) (k : Plain ν Q g M) (hd : Disjoint P Q) :
    Plain ν (P ∪ Q) (fun i => f i * g i) (K*M) := by
  have ht := h.bound
  obtain ⟨Y,hy,he⟩ := h
  obtain ⟨X,hx,hh⟩ := k
  refine ⟨Y*X,fun σ => ?_,fun i => (he i).mul (hh i) hd⟩
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul (hy σ) (hx σ) (abs_nonneg _) ht

theorem translated (h : Plain ν P f K) (hν : IsFreeBoundaryState betaChi ν) (u : Site) :
    Plain ν ((u + ·) '' P) (fun i => f i ∘ StatisticalMechanics.shift u) K := by
  obtain ⟨Y,hy,he⟩ := h
  exact ⟨_,fun _ => hy _,fun i => (he i).translated hν u⟩

theorem prod {ι : Type} (J : Finset ι) {D : ι → Set Site} {F : ι → I → Observable}
    {C : ι → ℝ} (hd : Set.PairwiseDisjoint (J : Set ι) D)
    (h : ∀ i ∈ J, Plain ν (D i) (F i) (C i)) :
    Plain ν (⋃ i ∈ J, D i) (fun y => ∏ i ∈ J, F i y) (∏ i ∈ J, C i) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact one
  | @insert i J hi ih =>
    simp only [prod_insert hi,Finset.set_biUnion_insert]
    have hs : (J : Set ι) ⊆ ↑(insert i J) := Finset.coe_subset.mpr (subset_insert ..)
    refine (h i (mem_insert_self ..)).mul (ih (fun _ ha _ hb hij => hd (hs ha) (hs hb) hij)
      (fun j hj => h _ (mem_insert_of_mem hj))) ?_
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨j,hj,hy⟩ := hy
    exact Set.disjoint_left.mp
      (hd (mem_insert_self ..) (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm) hx hy

end Plain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
