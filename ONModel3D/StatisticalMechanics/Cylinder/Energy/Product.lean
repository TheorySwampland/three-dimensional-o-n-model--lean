module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Definition
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A nonnegative family of one-mode factors with summably small
excess over one defines a summable product on finite occupations.
Finite rectangles bound arbitrary finite sets of occupations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Real Finset

variable {I : Type} {w : I → ℕ → ℝ} {g : I → ℝ}

theorem rectangle (hw : ∀ i n, 0 ≤ w i n) (h₀ : ∀ i, w i 0 = 1)
    (s : Finset (I →₀ ℕ)) (B : Finset I) (hB : ∀ a ∈ s, a.support ⊆ B) :
    ∑ a ∈ s, a.prod w ≤ ∏ i ∈ B, ∑ n ∈ s.image (fun a => a i), w i n := by
  classical
  let restrict (a : I →₀ ℕ) (i : B) := a i.val
  let t (i : B) := s.image fun a => a i.val
  let W (u : B → ℕ) := ∏ i : B, w i.val (u i)
  have hi : Set.InjOn restrict ↑s := by
    intro a ha b hb h
    ext i
    by_cases he : i ∈ B
    · exact congrFun h ⟨i,he⟩
    rw [Finsupp.notMem_support_iff.mp (mt (@hB a ha i) he),
      Finsupp.notMem_support_iff.mp (mt (@hB b hb i) he)]
  have hs : s.image restrict ⊆ Fintype.piFinset t := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ ha
  calc
    _ = ∑ u ∈ s.image restrict, W u := by
      rw [sum_image hi]
      refine sum_congr rfl fun a ha => ?_
      rw [Finsupp.prod_of_support_subset a (hB a ha) w (fun i _ => h₀ i)]
      exact (prod_coe_sort B (fun i => w i (a i))).symm
    _ ≤ ∑ u ∈ Fintype.piFinset t, W u :=
      sum_le_sum_of_subset_of_nonneg hs (fun u _ _ => prod_nonneg fun i _ => hw _ _)
    _ = ∏ i : B, ∑ n ∈ t i, w i.val n :=
      (prod_univ_sum t fun i n => w i.val n).symm
    _ = _ := prod_coe_sort B (fun i => ∑ n ∈ s.image (fun a => a i), w i n)

theorem finite_sum_le (hw : ∀ i n, 0 ≤ w i n) (h₀ : ∀ i, w i 0 = 1)
    (hg : Summable g) (hp : ∀ i, 0 ≤ g i)
    (h : ∀ i (t : Finset ℕ), ∑ n ∈ t, w i n ≤ 1 + g i) (s : Finset (I →₀ ℕ)) :
    ∑ a ∈ s, a.prod w ≤ Real.exp (∑' i, g i) := by
  classical
  let B := s.biUnion Finsupp.support
  have hB (a) (ha : a ∈ s) : a.support ⊆ B :=
    fun _ hj => mem_biUnion.mpr ⟨a,ha,hj⟩
  refine (rectangle hw h₀ s B hB).trans ?_
  calc
    _ ≤ ∏ i ∈ B, Real.exp (g i) := prod_le_prod₀
      (fun i _ => sum_nonneg fun _ _ => hw _ _)
      (fun i _ => (h i _).trans (by rw [add_comm]; exact Real.add_one_le_exp _))
    _ ≤ _ := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (hg.sum_le_tsum B fun i _ => hp i)

theorem summable_product (hw : ∀ i n, 0 ≤ w i n) (h₀ : ∀ i, w i 0 = 1)
    (hg : Summable g) (hp : ∀ i, 0 ≤ g i)
    (h : ∀ i (t : Finset ℕ), ∑ n ∈ t, w i n ≤ 1 + g i) :
    Summable (fun a : I →₀ ℕ => a.prod w) :=
  summable_of_sum_le (fun _ => prod_nonneg fun _ _ => hw _ _) (finite_sum_le hw h₀ hg hp h)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
