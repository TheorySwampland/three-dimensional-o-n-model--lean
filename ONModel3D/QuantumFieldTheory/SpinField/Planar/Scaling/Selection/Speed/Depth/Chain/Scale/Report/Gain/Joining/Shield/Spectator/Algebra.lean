module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Exchange
import Mathlib.Tactic.Ring

/-! Local replacement respects finite template sums and products on disjoint subtrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {P Q : Set Site} {X Y U V Z : Observable}
    {K M L N : ℝ}

namespace Exchange

theorem smul (h : Exchange ν P X Y) (c : ℝ) : Exchange ν P (c • X) (c • Y) := by
  refine ⟨h.left.smul c,h.right.smul c,
    fun _ _ e => congrArg (c * ·) (h.source e),
    fun _ _ e => congrArg (c * ·) (h.image e),fun Z hz hl => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,h.equal Z hz hl]

theorem add (h : Exchange ν P X Y) (k : Exchange ν P U V) :
    Exchange ν P (X+U) (Y+V) := by
  refine ⟨h.left.add k.left,h.right.add k.right,
    fun _ _ e => congrArg₂ (· + ·) (h.source e) (k.source e),
    fun _ _ e => congrArg₂ (· + ·) (h.image e) (k.image e),fun Z hz hl => ?_⟩
  simp only [Pi.add_apply,add_mul]
  exact (integral_add ((h.left.mul hz).integrable ν) ((k.left.mul hz).integrable ν)).trans
    ((congrArg₂ (· + ·) (h.equal Z hz hl) (k.equal Z hz hl)).trans
      (integral_add ((h.right.mul hz).integrable ν) ((k.right.mul hz).integrable ν)).symm)

theorem sub (h : Exchange ν P X Y) (k : Exchange ν P U V) :
    Exchange ν P (X-U) (Y-V) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))

theorem sum {ι : Type} (I : Finset ι) {F G : ι → Observable}
    (h : ∀ i ∈ I, Exchange ν P (F i) (G i)) :
    Exchange ν P (∑ i ∈ I, F i) (∑ i ∈ I, G i) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact refl (.of_continuous continuous_const) (fun _ _ _ => rfl)
  | @insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem prod {ι : Type} (I : Finset ι) {D : ι → Set Site} {F G : ι → Observable}
    (hd : Set.PairwiseDisjoint (I : Set ι) D)
    (h : ∀ i ∈ I, Exchange ν (D i) (F i) (G i)) :
    Exchange ν (⋃ i ∈ I, D i) (∏ i ∈ I, F i) (∏ i ∈ I, G i) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    exact refl (.of_continuous continuous_const) (fun _ _ _ => rfl)
  | @insert i I hi ih =>
    rw [prod_insert hi,prod_insert hi,Finset.set_biUnion_insert]
    have hs : (I : Set ι) ⊆ ↑(insert i I) := Finset.coe_subset.mpr (subset_insert ..)
    refine (h i (mem_insert_self ..)).mul (ih (fun _ ha _ hb hij => hd (hs ha) (hs hb) hij)
      (fun j hj => h _ (mem_insert_of_mem hj))) ?_
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨j,hj,hy⟩ := hy
    exact Set.disjoint_left.mp
      (hd (mem_insert_self ..) (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm) hx hy

theorem integral (h : Exchange ν P X Y) :
    (∫ σ, X σ ∂ν.toMeasure) = ∫ σ, Y σ ∂ν.toMeasure := by
  simpa only [mul_one] using h.equal (fun _ => 1) (.of_continuous continuous_const)
    (fun _ _ _ => rfl)

end Exchange

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
