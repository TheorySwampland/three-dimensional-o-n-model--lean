module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion.Excess

/-! A registered annulus can occur at most once in disjoint
residual factors. A single point of its support is sufficient
to certify that the same label is never charged twice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion

open Finset MeasureTheory Forest
open scoped Classical

variable {Ω ι : Type*}
    {α : Type*} {tag : ι → α} {X : ι → Ω → ℝ} {θ : ℝ} {U : Set α} {Y : Ω → ℝ}

def token (X : ι → Ω → ℝ) (θ : ℝ) (s : Finset ι) (ω : Ω) :=
  (∏ i ∈ s, X i) ω / θ^s.card

def Uses (tag : ι → α) (X : ι → Ω → ℝ) (θ : ℝ) (U : Set α) (Y : Ω → ℝ) : Prop :=
  ∃ s : Finset ι, (∀ i ∈ s, tag i ∈ U) ∧ Y = token X θ s

theorem token_union {s t : Finset ι} (hd : Disjoint s t) :
    token X θ (s ∪ t) = token X θ s * token X θ t := by
  funext ω
  rw [Pi.mul_apply,token,token,token,prod_union hd,Pi.mul_apply,card_union_of_disjoint hd,
    pow_add,div_mul_div_comm]

theorem uses_pack {r : Set α → (Ω → ℝ) → Prop}
    (h : ∀ {V Z}, r V Z → Uses tag X θ V Z) (hp : Pack r U Y) : Uses tag X θ U Y := by
  induction hp with
  | unit =>
    refine ⟨∅,fun i hi => (notMem_empty _ hi).elim,?_⟩
    funext ω
    simp [token]
  | single hs => exact h hs
  | enlarge he _ ih =>
    obtain ⟨s,hs,h₀⟩ := ih
    exact ⟨s,fun i hi => he (hs i hi),h₀⟩
  | join hd _ _ ih ik =>
    obtain ⟨s,hs,rfl⟩ := ih
    obtain ⟨t,ht,rfl⟩ := ik
    have hst : Disjoint s t := Finset.disjoint_left.mpr fun i hi hj =>
      Set.disjoint_left.mp hd (hs i hi) (ht i hj)
    exact ⟨s ∪ t,fun i hi => (mem_union.mp hi).imp (hs i) (ht i),(token_union hst).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion
end
