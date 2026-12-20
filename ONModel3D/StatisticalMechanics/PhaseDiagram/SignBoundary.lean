module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.SignPattern
public import ONModel3D.StatisticalMechanics.Specification

/-! Finite sign comparison for a nonnegative projected boundary and its
reflection. Every bond carries the unchanged orthogonal contribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Sign

variable {N : ℕ+} {β : ℝ} {Λ : Finset Site} {u : Spin N} {σ : SpinConfiguration N}

def W (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (η : Pattern N Λ)
    (b : Assignment Λ) : ℝ :=
  weight β Λ (fun x => (σ x).val) (signs u η b)

theorem W_pos (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (η : Pattern N Λ)
    (b : Assignment Λ) : 0 < W u β σ η b := Real.exp_pos _

theorem sum_W_mirror (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (η : Pattern N Λ) :
    ∑ b, W u β (rotateConfig (mirror u) σ) η b = ∑ b, W u β σ η b := by
  let f := fun b : Assignment Λ => fun i => !(b i)
  have hi : Function.Involutive f := fun b => funext fun i => Bool.not_not (b i)
  rw [← Equiv.sum_comp hi.toPerm (W u β (rotateConfig (mirror u) σ) η)]
  apply Finset.sum_congr rfl
  intro b _
  change W u β (rotateConfig (mirror u) σ) η (fun i => !(b i)) = _
  rw [W,signs_not]
  exact rotate_weight (mirror u) β Λ (fun x => (σ x).val) (signs u η b)

theorem foot_signs (u s : Spin N) (b : Bool) :
    foot u (flip u b (upper u s)) = foot u s := by
  rw [foot_flip,upper,foot_flip]

theorem foot_fill (u : Spin N) (σ : SpinConfiguration N) (η : Pattern N Λ)
    (b : Assignment Λ) (x : Site) :
    foot u (fillRegion Λ σ (signs u η b) x) = foot u (fillRegion Λ σ η x) := by
  by_cases h : x ∈ Λ
  · rw [fillRegion,fillRegion,dite_eq_left h,dite_eq_left h]
    exact foot_signs _ _ _
  · simp [fillRegion,h]

theorem height_order (hσ : ∀ x, 0 ≤ height u (σ x)) (η : Pattern N Λ) (b c : Assignment Λ)
    (x : Site) :
    let P := fun a => height u (fillRegion Λ σ (signs u η a) x)
    let M := fun a => height u (fillRegion Λ (rotateConfig (mirror u) σ) (signs u η a) x)
    M (b ⊓ c) = min (M b) (P c) ∧ P (b ⊔ c) = max (M b) (P c) := by
  intro P M
  by_cases h : x ∈ Λ
  · let i : ↥Λ := ⟨x,h⟩
    have hm := height_flip_mono (height_upper u (η i))
    simp only [P,M,fillRegion,dite_eq_left h,signs,Pi.inf_apply,Pi.sup_apply]
    exact ⟨hm.map_min,hm.map_max⟩
  · have he : height u (rotateConfig (mirror u) σ x) ≤ height u (σ x) :=
      (height_mirror u (σ x)).trans_le (neg_le_self (hσ x))
    simp only [P,M,fillRegion,dite_eq_right h,min_eq_left he,max_eq_right he,and_self]

theorem W_order (hβ : 0 ≤ β) (hσ : ∀ x, 0 ≤ height u (σ x)) (η : Pattern N Λ)
    (b c : Assignment Λ) :
    W u β (rotateConfig (mirror u) σ) η b * W u β σ η c ≤
    W u β (rotateConfig (mirror u) σ) η (b ⊓ c) * W u β σ η (b ⊔ c) := by
  simp only [W,weight_fill,← Real.exp_add,Real.exp_le_exp,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hβ
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  have hs := height_order hσ η b c e.1
  have ht := height_order hσ η b c (e.1 + Pi.single e.2 1)
  rw [inner_split u,inner_split u (fillRegion Λ σ (signs u η c) _),
    inner_split u (fillRegion Λ (rotateConfig (mirror u) σ) (signs u η (b ⊓ c)) _),
    inner_split u (fillRegion Λ σ (signs u η (b ⊔ c)) _)]
  simp only [foot_fill,hs.1,hs.2,ht.1,ht.2]
  rw [add_add_add_comm,add_add_add_comm (⟪_,_⟫_ℝ) (min _ _ * min _ _)]
  exact add_le_add le_rfl (pair_rearrange _ _ _ _)


theorem pattern_comparison (hβ : 0 ≤ β) (hσ : ∀ x, 0 ≤ height u (σ x))
    (F : C(Pattern N Λ,ℝ)) (hf : ∀ η, Monotone fun b => F (signs u η b)) :
    finiteExpectation β Λ (fun x => (σ x).val) (fun η => F (rotatePattern (mirror u) Λ η)) ≤
      finiteExpectation β Λ (fun x => (σ x).val) F := by
  let B := fun x => (σ x).val
  let R := rotatePattern (mirror u) Λ
  let G := fun η => F η * weight β Λ (mirror u ∘ B) η
  have he : (∫ η, F (R η) * weight β Λ B η ∂reference N Λ) = ∫ η, G η ∂reference N Λ := by
    rw [← (rotatePattern_measurePreserving (mirror u) Λ).integral_comp R.measurableEmbedding G]
    simp only [G,R,rotate_weight]
  have hc : Continuous G := F.continuous.mul (continuous_weight _ _ _)
  have hd : Continuous fun η => F η * weight β Λ B η := F.continuous.mul (continuous_weight _ _ _)
  unfold finiteExpectation
  dsimp only
  apply div_le_div_of_nonneg_right _ (partition_pos β Λ B).le
  rw [he]
  apply integral_le_of_signs u hc hd
  intro η
  exact ordered_sums_of_equal_mass (W_pos u β (rotateConfig (mirror u) σ) η)
    (W_pos u β σ η) (W_order hβ hσ η) (sum_W_mirror u β σ η) (hf η)

end Sign

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
