module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Equation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Block

/-! The table of two groups of slots in the observation equations is the mean of the product of two
tables corrected to the third order, positive/companion.md, the definition of the pair table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset MeasureTheory
open Tensor (corrected cumulant third)
open Series (cut)

variable {Ω V I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']

/-- The group of a slot. -/
def side : I ⊕ I' → Bool := Sum.elim (fun _ => true) fun _ => false

/-- The blocks of at most three slots in one group. -/
def Pure (B : Finset (I ⊕ I')) : Prop := Within side B ∧ #B ≤ 3

instance : DecidablePred (Pure : Finset (I ⊕ I') → Prop) := fun B => by unfold Pure; infer_instance

/-- A corrected product of two groups, when the correction only has blocks within the groups. -/
theorem wick_side (κ : Series (I ⊕ I') ℝ) (h : ∀ A, A.Nonempty → ¬ Within side A → κ A = 0)
    (t : I ⊕ I' → ℝ) : wick κ t univ = wick (pull Function.Embedding.inl κ) (t ∘ Sum.inl) univ *
      wick (pull Function.Embedding.inr κ) (t ∘ Sum.inr) univ := by
  have h₁ := prod_wick side κ t univ
  have h₂ : (wick κ t * expo (cross side κ)) univ = (wick κ t * expo (0 : Series (I ⊕ I') ℝ)) univ :=
    Series.mul_congr (fun _ _ => rfl) fun S _ => expo_congr fun A _ hA => by
      change (if ¬ Within side A then κ A else 0) = 0
      split_ifs with h₃
      · rfl
      · exact h A hA h₃
  rw [h₂,expo_zero,mul_one] at h₁
  rw [← h₁,groups,Fintype.prod_bool]
  have h₃ : (univ.filter fun i : I ⊕ I' => side i = true) = univ.map Function.Embedding.inl := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_map]
    rcases i with i | i <;> simp [side]
  have h₄ : (univ.filter fun i : I ⊕ I' => side i = false) = univ.map Function.Embedding.inr := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_map]
    rcases i with i | i <;> simp [side]
  rw [h₃,h₄]
  exact congrArg₂ (· * ·) (congrFun (pull_wick Function.Embedding.inl κ t) univ)
    (congrFun (pull_wick Function.Embedding.inr κ t) univ)

/-- The product of two tables corrected to the third order as one corrected product. -/
theorem third_mul_third (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (x : I → V) (y : I' → V) (ω : Ω) :
    third E Q x ω * third E Q y ω =
      wick (cut Pure (cumul E (Sum.elim (fun i => Q (x i)) fun i => Q (y i))))
        (fun i => Sum.elim (fun i => Q (x i)) (fun i => Q (y i)) i ω) univ := by
  rw [wick_side]
  · have k {J : Type} [Fintype J] [DecidableEq J] (φ : J ↪ I ⊕ I') (z : J → V)
        (hφ : ∀ B : Finset J, Within side (B.map φ))
        (hz : (Sum.elim (fun i => Q (x i)) fun i => Q (y i)) ∘ φ = fun i => Q (z i)) :
        third E Q z ω = wick (pull φ (cut Pure (cumul E (Sum.elim (fun i => Q (x i)) fun i => Q (y i)))))
          ((fun i => Sum.elim (fun i => Q (x i)) (fun i => Q (y i)) i ω) ∘ φ) univ := by
      rw [third,corrected_eq]
      have h₁ : ((fun i => Sum.elim (fun i => Q (x i)) (fun i => Q (y i)) i ω) ∘ φ) =
          fun i => Q (z i) ω := funext fun i => congrFun (congrFun hz i) ω
      rw [h₁]
      refine wick_congr _ fun A _ hA => ?_
      rw [pull,cut,cumul_apply,cumulant_map E φ _ hA,hz]
      have h₂ : Pure (A.map φ) ↔ #A ≤ 3 := by rw [Pure,card_map,and_iff_right (hφ A)]
      simp only [h₂]
    rw [k Function.Embedding.inl x (fun B => ?_) rfl,k Function.Embedding.inr y (fun B => ?_) rfl]
    · rfl
    · intro i hi j hj
      obtain ⟨a,_,rfl⟩ := mem_map.mp hi
      obtain ⟨b,_,rfl⟩ := mem_map.mp hj
      rfl
    · intro i hi j hj
      obtain ⟨a,_,rfl⟩ := mem_map.mp hi
      obtain ⟨b,_,rfl⟩ := mem_map.mp hj
      rfl
  · intro A _ hA
    rw [cut,ite_eq_right fun h => hA h.1]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk

open Finset MeasureTheory Table.Partition

variable {Ω V I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)

theorem wide_sum {ι : Type} (s : Finset ι) (k : ℕ) (ξ : Report.Record K) (c : ι → ℝ) {F : ι → Ω → ℝ}
    (hF : ∀ i ∈ s, Tame μ (F i)) : T.wide k ξ (fun ω => ∑ i ∈ s, c i * F i ω) =
      ∑ i ∈ s, c i * T.wide k ξ (F i) := by
  simp only [wide]
  have h₁ : (fun ω => T.shadow k ξ ω * ∑ i ∈ s, c i * F i ω) =
      fun ω => ∑ i ∈ s, c i * (T.shadow k ξ ω * F i ω) := funext fun ω => by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [h₁,integral_finsetSum _ fun i hi =>
    ((hF i hi).integrable (T.shadow_integrable k ξ)).const_mul _,sum_div]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul,mul_div_assoc]

/-- The pair table of the observation equations is the mean of the product of two tables. -/
theorem double_univ (k : ℕ) (ξ : Report.Record K) {Q : V → Ω → ℝ} (hQ : ∀ a, Tame μ (Q a))
    (x : I → V) (y : I' → V) :
    T.double Pure (fun _ => 1) (Sum.elim (fun i => Q (x i)) fun i => Q (y i)) k ξ univ =
      T.wide k ξ fun ω => Tensor.third (T.mean k ξ) Q x ω * Tensor.third (T.mean k ξ) Q y ω := by
  let f : I ⊕ I' → Ω → ℝ := Sum.elim (fun i => Q (x i)) fun i => Q (y i)
  have hf (i : I ⊕ I') : Tame μ (f i) := by
    rcases i with i | i
    exacts [hQ _,hQ _]
  let κ : Series (I ⊕ I') ℝ := Series.cut Pure (cumul (T.mean k ξ) f)
  have h₁ : (fun ω => Tensor.third (T.mean k ξ) Q x ω * Tensor.third (T.mean k ξ) Q y ω) =
      fun ω => ∑ S ∈ (univ : Finset (I ⊕ I')).powerset, expo (-κ) S * ∏ i ∈ univ \ S, f i ω := by
    funext ω
    rw [third_mul_third,wick,mul_comm]
    exact Series.mul_apply _ _ _
  have h₄ := T.wide_sum (univ : Finset (I ⊕ I')).powerset k ξ (fun S => expo (-κ) S)
    (F := fun S ω => ∏ i ∈ univ \ S, f i ω) fun S _ => Tame.prod _ hf
  rw [h₁]
  refine Eq.trans ?_ h₄.symm
  rw [double,corrected]
  refine (Series.mul_apply _ _ _).trans (sum_congr rfl fun S _ => ?_)
  have h₂ : moments (T.mean k ξ) (fun _ => 1) f = moment (T.mean k ξ) f := by
    ext B
    simp only [moments,moment,one_mul]
  have h₃ : moments (T.wide k ξ) (fun _ => 1) f = moment (T.wide k ξ) f := by
    ext B
    simp only [moments,moment,one_mul]
  change expo (-Series.cut Pure (loga (moments (T.mean k ξ) (fun _ => 1) f))) S *
    moments (T.wide k ξ) (fun _ => 1) f (univ \ S) = _
  rw [h₂,h₃]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk
end
