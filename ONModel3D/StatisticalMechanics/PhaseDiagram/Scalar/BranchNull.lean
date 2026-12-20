module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BranchExit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Disjoint translates on the grid of side 2r+1 give a volume count.
The three-branch events are bounded by the size of the outer shell,
continuity/scalar-phase §4.2. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical (mem_box_norm)

theorem three_count {ι : Type*} (G : SimpleGraph Site)
    (hstep : ∀ ⦃x y⦄, G.Adj x y → dist x y ≤ 1)
    (l : ℕ) (J : Finset ι) (D : ι → Set Site)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (D i) (D j))
    (hin : ∀ i ∈ J, D i ⊆ (box l : Set Site))
    (ht : ∀ i ∈ J, Three G (D i)) : J.card ≤ (box (l+1) \ box l).card := by
  refine branch_count G _ J D hd (fun i hi => (ht i hi).1) ?_
    (fun i hi => (ht i hi).boundary hstep (hin i hi))
  exact fun i hi => Set.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 (hin i hi h)

private theorem grid_inside (r n : ℕ) {i : Site} (hi : i ∈ box n) :
    move ((2*r+1) • i) (box r) ⊆ box ((2*r+1)*n+r) := by
  intro y hy
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
  change (2*r+1) • i + v ∈ box _
  rw [mem_box_norm, Nat.cast_add, Nat.cast_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_nsmul_le.trans
    (mul_le_mul_of_nonneg_left (mem_box_norm.mp hi) (Nat.cast_nonneg _))) (mem_box_norm.mp hv))

private theorem grid_disjoint (r : ℕ) {i j : Site} (hne : i ≠ j) :
    Disjoint (move ((2*r+1) • i) (box r) : Set Site) (move ((2*r+1) • j) (box r)) := by
  refine Set.disjoint_left.mpr fun z hi hj => hne ?_
  obtain ⟨s, hs, he⟩ := Finset.mem_map.mp hi
  obtain ⟨t, ht, he'⟩ := Finset.mem_map.mp hj
  have eq : (2*r+1) • i + s = (2*r+1) • j + t := he.trans he'.symm
  funext k
  by_contra hn
  have hsk := (Pressure.box_mem_iff s r).mp hs k
  have htk := (Pressure.box_mem_iff t r).mp ht k
  have hk := congrFun eq k
  simp only [Pi.add_apply, Pi.smul_apply] at hk
  simp only [nsmul_eq_mul] at hk
  have hdiff : ((2*r+1 : ℕ) : ℤ) * (i k - j k) = t k - s k := by rw [mul_sub]; omega
  have hgap : ((2*r+1 : ℕ) : ℤ) ≤ |t k - s k| := by
    rw [← hdiff, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    exact le_mul_of_one_le_right (Int.natCast_nonneg _) (Int.one_le_abs (sub_ne_zero.mpr hn))
  have hnear : |t k - s k| ≤ 2 * (r : ℤ) := abs_le.mpr (by omega)
  omega

private theorem shell_bound (l : ℕ) :
    ((box (l+1) \ box l).card : ℝ) ≤ 26 * (l+1 : ℝ)^2 := by
  rw [Finset.card_sdiff_of_subset (Pressure.box_succ l),
    Nat.cast_sub (Finset.card_le_card (Pressure.box_succ l)), Pressure.box_card, Pressure.box_card]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) l]

theorem three_null {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → SimpleGraph Site) (hstep : ∀ ω, ∀ ⦃x y⦄, (G ω).Adj x y → dist x y ≤ 1)
    (r : ℕ) (hmeas : ∀ z, MeasurableSet {ω | Three (G ω) (move z (box r) : Set Site)})
    (hstat : ∀ z, μ {ω | Three (G ω) (move z (box r) : Set Site)} =
      μ {ω | Three (G ω) (box r : Set Site)}) :
    μ {ω | Three (G ω) (box r : Set Site)} = 0 := by
  classical
  let D (i : Site) : Set Site := move ((2*r+1) • i) (box r)
  let A (i : Site) := {ω | Three (G ω) (D i)}
  let p := μ.real {ω | Three (G ω) (box r : Set Site)}
  have hm (i) : MeasurableSet (A i) := hmeas _
  have hi (i) : Integrable ((A i).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (hm i)
  have he (i) : μ.real (A i) = p := congrArg ENNReal.toReal (hstat _)
  have h (n : ℕ) : (2 * (n : ℝ) + 1) * p ≤ 26 * (2 * (r : ℝ) + 1)^2 := by
    let l := (2*r+1)*n+r
    let K := (box (l+1) \ box l).card
    have hω (ω : Ω) : (∑ i ∈ box n, (A i).indicator (1 : Ω → ℝ) ω) ≤ (K : ℝ) := by
      simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
      exact_mod_cast three_count (G ω) (hstep ω) l ((box n).filter fun i => ω ∈ A i) D
        (fun _ _ _ _ hne => grid_disjoint r hne)
        (fun _ h => grid_inside r n (Finset.mem_filter.mp h).1)
        (fun _ h => (Finset.mem_filter.mp h).2)
    have ht := integral_mono (integrable_finsetSum (box n) fun i _ => hi i)
      (integrable_const (K : ℝ)) hω
    rw [integral_finsetSum _ (fun i _ => hi i), integral_const, probReal_univ, one_smul] at ht
    simp only [integral_indicator_one (hm _), he, Finset.sum_const, nsmul_eq_mul, Pressure.box_card,
      Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at ht
    have hl : (l : ℝ) + 1 ≤ (2 * (r : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
      unfold l
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) n]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 * (n : ℝ) + 1)^2)
    calc
      _ = (2 * (n : ℝ) + 1)^3 * p := by ring
      _ ≤ 26 * (l + 1 : ℝ)^2 := ht.trans (shell_bound l)
      _ ≤ 26 * ((2 * (r : ℝ) + 1) * (2 * (n : ℝ) + 1))^2 := by gcongr
      _ = _ := by ring
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  change p = 0
  by_contra hn
  have hp : 0 < p := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  obtain ⟨n, hgt⟩ := exists_nat_gt (26 * (2 * (r : ℝ) + 1)^2 / p)
  exact (div_lt_iff₀ hp).mp hgt |>.not_ge ((mul_le_mul_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : (n : ℝ) ≤ 2 * (n : ℝ) + 1) hp.le).trans (h n))

theorem ae_not_three {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → SimpleGraph Site) (hstep : ∀ ω, ∀ ⦃x y⦄, (G ω).Adj x y → dist x y ≤ 1)
    (r : ℕ) (hmeas : ∀ z, MeasurableSet {ω | Three (G ω) (move z (box r) : Set Site)})
    (hstat : ∀ z, μ {ω | Three (G ω) (move z (box r) : Set Site)} =
      μ {ω | Three (G ω) (box r : Set Site)}) :
    ∀ᵐ ω ∂μ, ∀ z, ¬ Three (G ω) (move z (box r) : Set Site) := by
  refine ae_all_iff.mpr fun z => ?_
  rw [ae_iff]
  simp only [not_not]
  exact (hstat z).trans (three_null μ G hstep r hmeas hstat)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
