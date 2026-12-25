module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Reserve
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Input

/-! The bounds of the two-point function of the double labels, output C2: from above by `Star`
at all points, from below by reflection positivity, as a quadratic form on one side of a plane
and so at the mirror images, decay-vanish.md, 四.11. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (corner)
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (complex_nonneg)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {a : Fin 3} {m δ : ℝ}

theorem below_pane {p : Space} (hp : p a < m) (R : ℕ) :
    (Normal.axis a).ht (corner R p) ≤ pane m R := by
  rw [Normal.axis_ht]
  refine Int.le_floor.mpr ?_
  push_cast
  have h1 : ((corner R p a : ℤ) : ℝ) ≤ R * p a := Int.floor_le _
  have h2 : (R:ℝ) * p a ≤ R * m := mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg R)
  linarith

theorem excess_nonneg (h : Threshold.BoundaryState β ν) (α : ℝ) (c : Fin n → ℝ)
    {x y z : Fin n → Site} (e : Normal) {k : ℤ} (hx : ∀ l, e.ht (x l) ≤ k) (hy : ∀ l, e.ht (y l) ≤ k)
    (hz : ∀ l, e.ht (z l) ≤ k) (R : ℕ) :
    0 ≤ echo ν e k (combination i j ν R (excess α c x y z)) := by
  let A : Set Site := Set.range x ∪ (Set.range y ∪ Set.range z)
  refine complex_nonneg (Growth.reflected h).1 e (A := A) ((Set.finite_range x).union
    ((Set.finite_range y).union (Set.finite_range z))) (.inl ?_) (continuous_combination i j ν R _)
      fun σ τ hs => ?_
  · rintro _ (⟨l,rfl⟩ | ⟨l,rfl⟩ | ⟨l,rfl⟩)
    exacts [hx l,hy l,hz l]
  · unfold combination
    refine congrArg List.sum (List.map_congr_left fun t ht => congrArg _ (value_congr fun d hd w hw => ?_))
    obtain ⟨l,-,hl⟩ := List.mem_flatMap.mp ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · rw [List.mem_singleton.mp hd] at hw
      rw [Finset.mem_singleton.mp hw]
      exact hs (.inl ⟨l,rfl⟩)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl | rfl
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hw)]
        exact hs (.inr (.inl ⟨l,rfl⟩))
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hw)]
        exact hs (.inr (.inr ⟨l,rfl⟩))

/-- The lower bound as a quadratic form. -/
theorem reserve (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) (c : Fin n → ℝ)
    {p : Fin n → Space} (hp : ∀ k, p k a < m) {η : ℝ} (hη : 0 < η) : ∀ᶠ R in atTop,
      -η ≤ ∑ k, ∑ l, c k * c l * (read i j ν [.pole true (p k),.pole false (image a m (p l))] R -
        2 * coefficient i j ν R ^ 2 * ‖p k - image a m (p l)‖⁻¹ ^ 2) := by
  obtain ⟨A,B,hA,hα⟩ := hf.positive h hij
  obtain ⟨b,hb⟩ := (hf.positive h hij).norm_le
  -- the reflected square for legs at a small distance
  have key (δ : ℝ) (hδ : 0 < δ) : Tendsto (fun R => echo ν (.axis a) (pane m R)
      (combination i j ν R (excess (coefficient i j ν R) c (fun k => corner R (p k))
        (fun k => corner R (slide (p k) a (-δ))) fun k => corner R (slide (p k) a (-(2 * δ))))) -
      ∑ k, ∑ l, c k * c l * (read i j ν [.pole true (p k),.pole false (image a m (p l))] R -
        2 * coefficient i j ν R ^ 2 * allot a m δ (p k) (p l))) atTop (𝓝 0) := by
    have hs (k : Fin n) : slide (p k) a (-δ) a < m := by rw [slide_self]; linarith [hp k]
    have hs' (k : Fin n) : slide (p k) a (-(2 * δ)) a < m := by rw [slide_self]; linarith [hp k]
    have hd (k : Fin n) : slide (p k) a (-δ) a ≠ slide (p k) a (-(2 * δ)) a := by
      rw [slide_self,slide_self]
      intro
      linarith
    have h1 (k l : Fin n) := (((glass_poles h hij hf (hp k) (hp l)).sub (tendsto_mul_zero hb
      (glass_right h hij hf (hd l) (hs l) (hs' l) (hp k)))).sub (tendsto_mul_zero hb
        (glass_left h hij hf (hd k) (hs k) (hs' k) (hp l)))).add (tendsto_mul_zero hb
          (tendsto_mul_zero hb (glass_spots h hij hf (hd k) (hs k) (hs' k) (hd l) (hs l) (hs' l))))
    have h2 := tendsto_finsetSum Finset.univ fun k _ => tendsto_finsetSum Finset.univ
      fun l _ => (h1 k l).const_mul (c k * c l)
    simp only [sub_zero,add_zero,mul_zero,Finset.sum_const_zero] at h2
    refine h2.congr fun R => ?_
    rw [excess_echo,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [allot,glass]
    ring
  -- the choice of the distance
  let D (δ : ℝ) : ℝ := ∑ k, ∑ l, |c k * c l| * |allot a m δ (p k) (p l) - ‖p k - image a m (p l)‖⁻¹ ^ 2|
  have hD : Tendsto D (𝓝 0) (𝓝 0) := by
    have h1 := tendsto_finsetSum Finset.univ fun k _ => tendsto_finsetSum Finset.univ
      fun l _ => (((allot_limit (hp k) (hp l)).sub_const (‖p k - image a m (p l)‖⁻¹ ^ 2)).abs).const_mul
        |c k * c l|
    simpa only [sub_self,abs_zero,mul_zero,Finset.sum_const_zero] using h1
  have hB : 0 < B := by
    obtain ⟨R,h1,h2⟩ := hα.exists
    linarith
  obtain ⟨δ,h1,hδ⟩ := (((hD.eventually_lt_const (by positivity : 0 < η / (4 * B ^ 2))).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
  filter_upwards [(key δ hδ).eventually_lt_const (half_pos hη),hα] with R h2 h3
  have h4 := excess_nonneg (i := i) (j := j) (ν := ν) h (coefficient i j ν R) c (.axis a)
    (x := fun k => corner R (p k)) (y := fun k => corner R (slide (p k) a (-δ)))
    (z := fun k => corner R (slide (p k) a (-(2 * δ)))) (k := pane m R) (fun k => below_pane (hp k) R)
    (fun k => below_pane (by rw [slide_self]; linarith [hp k,Set.mem_Ioi.mp hδ]) R)
    (fun k => below_pane (by rw [slide_self]; linarith [hp k,Set.mem_Ioi.mp hδ]) R) R
  set α := coefficient i j ν R
  have h5 : ∑ k, ∑ l, c k * c l * (read i j ν [.pole true (p k),.pole false (image a m (p l))] R -
      2 * α ^ 2 * allot a m δ (p k) (p l)) - ∑ k, ∑ l, c k * c l *
        (read i j ν [.pole true (p k),.pole false (image a m (p l))] R -
          2 * α ^ 2 * ‖p k - image a m (p l)‖⁻¹ ^ 2) ≤ 2 * α ^ 2 * D δ := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have h6 := neg_abs_le ((c k * c l) * (allot a m δ (p k) (p l) - ‖p k - image a m (p l)‖⁻¹ ^ 2))
    rw [abs_mul] at h6
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2 * α ^ 2)
    linarith
  have h6 : 2 * α ^ 2 * D δ ≤ η / 2 := by
    have h7 : 0 ≤ D δ := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => by positivity
    calc _ ≤ 2 * B ^ 2 * (η / (4 * B ^ 2)) := by
          have h8 : α ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (hA.le.trans h3.1) h3.2 2
          exact mul_le_mul (by linarith) h1.le h7 (by positivity)
      _ = _ := by
          field_simp
          norm_num
  linarith

theorem image_eq {p q : Space} (h : ∀ l, l ≠ a → p l = q l) : image a ((p a + q a) / 2) p = q := by
  ext l
  by_cases hl : l = a
  · subst hl
    rw [image_self]
    ring
  · simp only [image,slide,ite_eq_right hl,h l hl]

/-- Output C2 for two double labels. -/
theorem pinch (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) : Pinch i j ν := by
  intro p q hpq η hη
  refine (Filter.Eventually.and ?_ (double_upper h hij hf hpq hη))
  by_cases ha : ∃ a : Fin 3, ∀ l, l ≠ a → p l = q l
  · obtain ⟨a,ha⟩ := ha
    -- the case of a point below its mirror image
    have key (p q : Space) (ha : ∀ l, l ≠ a → p l = q l) (hlt : p a < q a) : ∀ᶠ R in atTop,
        2 * coefficient i j ν R ^ 2 * ‖p - q‖⁻¹ ^ 2 - η ≤ read i j ν [.pole true p,.pole false q] R := by
      filter_upwards [reserve (n := 1) (a := a) (m := (p a + q a) / 2) h hij hf (fun _ => 1)
        (p := fun _ => p) (fun _ => by linarith) hη] with R hR
      simp only [Finset.univ_unique,Finset.sum_singleton,image_eq ha,one_mul] at hR
      linarith
    have hne : p a ≠ q a := fun h => hpq (PiLp.ext fun l => by
      by_cases hl : l = a
      · rw [hl,h]
      · exact ha l hl)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · filter_upwards [key p q ha hlt] with R hR _ using hR
    · filter_upwards [key q p (fun l hl => (ha l hl).symm) hlt] with R hR _
      have h1 : read i j ν [.pole true p,.pole false q] R = read i j ν [.pole true q,.pole false p] R := by
        rw [← read_flip]
        exact read_perm (.swap _ _ _)
      rw [h1,norm_sub_rev]
      exact hR
  · exact .of_forall fun R h => absurd h ha

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
