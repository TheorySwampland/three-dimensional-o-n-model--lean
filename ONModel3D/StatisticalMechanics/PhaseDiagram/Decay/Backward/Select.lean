module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Delete
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.StateArm
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Linear

/-! The deletion of the inner sites with a long time and the comparison of the fourth arm
masses at two scales, reconnect/backward.md (2). The inner window is the normalized
indicator of the remaining sites, so its share of one end is the mean rate of these sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open MeasureTheory Finset
open Duration (Window windowed unit arm visit stay row two windowed_nonneg unit_nonneg)
open Threshold (BoundaryState)

variable {N : ℕ+} {i j l : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : Window} {c g v e K H s z : ℝ} {E : Site → Site → ℝ} {S : Finset Site}

/-- Few sites have a value much larger than the mean. -/
theorem exists_low {f : Site → ℝ} {A L : ℝ} (hf : ∀ y ∈ S, 0 ≤ f y) (hs : ∑ y ∈ S, f y ≤ A)
    (hL : 0 < L) : ∃ T ⊆ S, (∀ y ∈ T, f y ≤ L) ∧ (S.card : ℝ) - A / L ≤ T.card := by
  classical
  refine ⟨S.filter fun y => f y ≤ L, filter_subset _ _, fun y hy => (mem_filter.mp hy).2, ?_⟩
  have h1 := card_filter_add_card_filter_not (s := S) (fun y => f y ≤ L)
  have h2 : ((S.filter fun y => ¬f y ≤ L).card : ℝ) * L ≤ A := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ f L fun y hy => (not_le.mp (mem_filter.mp hy).2).le).trans ?_
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y hy _ => hf y hy).trans hs
  have h3 := (le_div_iff₀ hL).mpr h2
  have h4 : ((S.filter fun y => f y ≤ L).card : ℝ) + (S.filter fun y => ¬f y ≤ L).card = S.card := by
    exact_mod_cast h1
  linarith

/-- The constant of the total rate of four arms. -/
def cost (e K H s : ℝ) : ℝ :=
  let A (a : ℕ) := 192 * toll a * K / e * H
  let L₂ := 8 * √K * H / s + 1
  8 * (A 2 * (4 * (A 1 * L₂) / s + 1))

theorem cost_nonneg (he : 0 < e) (hK : 0 ≤ K) (hH : 0 ≤ H) (hs : 0 < s) : 0 ≤ cost e K H s := by
  have h1 := toll_pos 1
  have h2 := toll_pos 2
  simp only [cost]
  positivity

/-- A fixed part of the inner sites has a bounded mean rate of single ends. -/
theorem Bounds.select (h : BoundaryState β ν) (hij : i ≠ j) (hi : l ≠ i) (hj : l ≠ j)
    (hB : Bounds i j ν W c g v e K H E S) (hs : 0 < s) (hS : s * v ≤ S.card) :
    ∃ T ⊆ S, s * v / 2 ≤ T.card ∧ ∑ y ∈ T, visit i j ν W 4 y ≤ cost e K H s * (g * v) := by
  have hc := hB.c_pos
  have hg := hB.g_pos
  have hv := hB.v_pos
  have he := hB.e_pos
  have hK := hB.K_nonneg
  have hH := hB.H_nonneg
  have ht1 := toll_pos 1
  have ht2 := toll_pos 2
  let A (a : ℕ) := 192 * toll a * K / e * H
  let L₂ := 8 * √K * H / s + 1
  let L₃ := 4 * (A 1 * L₂) / s + 1
  have hL₂ : 0 < L₂ := by positivity
  have hA1 : 0 ≤ A 1 := by positivity
  have hA2 : 0 ≤ A 2 := by positivity
  have hL₃ : 0 < L₃ := by positivity
  have hcg := mul_pos hc hg
  have hpart {X L : ℝ} (hX : 0 ≤ X) (hL : L = 4 * X / s + 1) :
      X * (c * g * v) / (L * (c * g)) ≤ s * v / 4 := by
    have hL0 : 0 < L := by rw [hL]; positivity
    rw [div_le_iff₀ (mul_pos hL0 hcg)]
    have h1 : 4 * X ≤ s * L := by
      rw [hL, mul_add, mul_div_cancel₀ _ hs.ne', mul_one]
      linarith
    have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ c * g * v / 4)
    linarith
  obtain ⟨T₂, hT₂, h2, n2⟩ := exists_low (f := stay i j l ν W 2) (L := L₂ * (c * g))
    (fun y hy => hB.stay_nonneg h hij hi hj (by simp) hy) (hB.time_two h hij hi hj)
      (mul_pos hL₂ hcg)
  have hB₂ := hB.mono hT₂
  have t3 := hB₂.time_next h hij hi hj (a := 1) (by simp) (mul_pos hL₂ hcg).le h2
  obtain ⟨T₃, hT₃, h3, n3⟩ := exists_low (f := stay i j l ν W 3) (L := L₃ * (c * g))
    (fun y hy => hB₂.stay_nonneg h hij hi hj (by simp) hy) t3 (mul_pos hL₃ hcg)
  have hB₃ := hB₂.mono hT₃
  have t4 := hB₃.time_next h hij hi hj (a := 2) (by simp) (mul_pos hL₃ hcg).le h3
  refine ⟨T₃, hT₃.trans hT₂, ?_, ?_⟩
  · have p2 := hpart (X := 2 * √K * H) (L := L₂) (by positivity) (by simp only [L₂]; ring)
    have p3 := hpart (X := A 1 * L₂) (L := L₃) (by positivity) rfl
    have q3 : 192 * toll 1 * K / e * H * v * (L₂ * (c * g)) = A 1 * L₂ * (c * g * v) := by
      simp only [A]
      ring
    rw [q3] at n3
    linarith
  · have hA := hB.arm_pos 4 (by simp)
    have hvis (y : Site) (hy : y ∈ T₃) : visit i j ν W 4 y ≤ 8 / c * stay i j l ν W 4 y := by
      have g4 := hB₃.good y hy 4 (by simp)
      have st := hB₃.stay_nonneg h hij hi hj (k := 4) (by simp) hy
      have vl := visit_le h hij hi hj hB.nonneg (k := 4) (by norm_num) hA
        ((mul_pos (half_pos hc) hA).trans_le g4)
      have vn : 0 ≤ visit i j ν W 4 y := by
        refine div_nonneg (windowed_nonneg h hij
          (fun u hu => Multiset.eq_of_mem_replicate hu ▸ unit_nonneg 0) fun u hu => ?_)
          (mul_nonneg (Nat.cast_nonneg _) hA.le)
        rcases Multiset.mem_add.mp hu with h | h <;> rw [Multiset.eq_of_mem_replicate h]
        exacts [unit_nonneg _, hB.nonneg]
      have h1 : visit i j ν W 4 y * (c / 2 * arm i j ν W 4) ≤
          2 * stay i j l ν W 4 y * (2 * arm i j ν W 4) :=
        (mul_le_mul_of_nonneg_left g4 vn).trans (vl.trans
          (mul_le_mul_of_nonneg_left (hB₃.once_le y hy) (by positivity)))
      have h2 : visit i j ν W 4 y * c ≤ 8 * stay i j l ν W 4 y := by
        refine le_of_mul_le_mul_right ?_ hA
        linarith only [h1]
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      exact h2
    calc _ ≤ ∑ y ∈ T₃, 8 / c * stay i j l ν W 4 y := sum_le_sum hvis
      _ = 8 / c * ∑ y ∈ T₃, stay i j l ν W 4 y := by rw [mul_sum]
      _ ≤ 8 / c * (192 * toll 2 * K / e * H * v * (L₃ * (c * g))) :=
        mul_le_mul_of_nonneg_left t4 (by positivity)
      _ = _ := by
        simp only [cost, L₃, L₂, A]
        field_simp

/-- The normalized indicator of a set of sites. -/
def flat (ν : ProbabilityMeasure (SpinConfiguration N)) (i j : Fin N) (T : Finset Site) : Window :=
  ∑ y ∈ T, Finsupp.single y (∑ x ∈ T, charge i j 1 ν x)⁻¹

theorem flat_apply (T : Finset Site) (x : Site) :
    flat ν i j T x = open Classical in if x ∈ T then (∑ x ∈ T, charge i j 1 ν x)⁻¹ else 0 := by
  classical
  simp [flat, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem windowed_flat (T : Finset Site) (P M : Multiset Window) :
    windowed i j ν P (flat ν i j T ::ₘ M) =
      (∑ x ∈ T, charge i j 1 ν x)⁻¹ * ∑ y ∈ T, windowed i j ν P (unit y ::ₘ M) := by
  rw [← Duration.slot_apply, flat, map_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [show Finsupp.single y (∑ x ∈ T, charge i j 1 ν x)⁻¹ =
    (∑ x ∈ T, charge i j 1 ν x)⁻¹ • unit y by simp [unit], map_smul, smul_eq_mul,
    Duration.slot_apply]

/-- The fourth arm mass of the flat window against that of `W`. -/
theorem arm_flat_le (h : BoundaryState β ν) (hij : i ≠ j) (hW : 0 ≤ W) (hA : 0 < arm i j ν W 4)
    {T : Finset Site} {G : ℝ} (hZ : 0 < ∑ x ∈ T, charge i j 1 ν x)
    (hG : ∑ y ∈ T, visit i j ν W 4 y ≤ G * ∑ x ∈ T, charge i j 1 ν x) :
    arm i j ν (flat ν i j T) 4 ≤ G ^ 4 * arm i j ν W 4 := by
  have he (w : Window) : Decay.Graph.State.arm i j ν (unit 0) 4 w = arm i j ν w 4 := by
    simp [Decay.Graph.State.arm, Decay.Graph.State.mass, arm, row]
  have hf : 0 ≤ flat ν i j T := fun x => by
    rw [flat_apply]
    split_ifs
    exacts [(inv_pos.mpr hZ).le, le_rfl]
  have hl := Decay.Graph.State.arm_le h hij (unit_nonneg 0) hW hf (k := 4) (by norm_num)
    (by rwa [he])
  have hs : Decay.Graph.State.share i j ν (unit 0) 4 W (flat ν i j T) =
      (∑ x ∈ T, charge i j 1 ν x)⁻¹ * ∑ y ∈ T, visit i j ν W 4 y := by
    rw [Decay.Graph.State.share, windowed_flat, mul_div_assoc, sum_div]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    rw [visit, arm, mul_div_cancel₀ _ (by positivity)]
    simp only [row, Multiset.replicate_zero, zero_add, Multiset.replicate_one,
      Multiset.singleton_add, Nat.sub_zero]
  have hn : 0 ≤ (∑ x ∈ T, charge i j 1 ν x)⁻¹ * ∑ y ∈ T, visit i j ν W 4 y := by
    refine mul_nonneg (inv_pos.mpr hZ).le (sum_nonneg fun y _ => div_nonneg (windowed_nonneg h hij
      (fun u hu => Multiset.eq_of_mem_replicate hu ▸ unit_nonneg 0) fun u hu => ?_)
        (mul_nonneg (Nat.cast_nonneg _) hA.le))
    rcases Multiset.mem_add.mp hu with h | h <;> rw [Multiset.eq_of_mem_replicate h]
    exacts [unit_nonneg _, hW]
  rw [he, he, hs, div_le_iff₀ hA] at hl
  refine hl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn ?_ 4) hA.le)
  rw [inv_mul_le_iff₀ hZ, mul_comm]
  exact hG

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
