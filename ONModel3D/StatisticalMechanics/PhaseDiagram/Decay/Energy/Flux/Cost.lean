module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Price

/-! The shell errors of reconnect/prefix.md: a geometric average of the
summable energies dominates the square of the shell sum and is summable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

variable {x : ℕ → ℝ} {B : ℝ}

/-- The error `E_L ^ 2` at the scale `2 ^ l`. -/
def error (x : ℕ → ℝ) (l : ℕ) : ℝ := 8 * ∑' h, (1/2:ℝ)^h * x (h + (l-1))

theorem half_summable (hx : ∀ h, 0 ≤ x h) (hB : ∀ h, x h ≤ B) (n : ℕ) :
    Summable fun h => (1/2:ℝ)^h * x (h+n) := by
  have hg : Summable fun h : ℕ => (1/2:ℝ)^h := summable_geometric_two
  exact Summable.of_nonneg_of_le (fun h => mul_nonneg (by positivity) (hx _))
    (fun h => mul_le_mul_of_nonneg_left (hB _) (by positivity)) (hg.mul_right B)

theorem error_nonneg (hx : ∀ h, 0 ≤ x h) (l : ℕ) : 0 ≤ error x l :=
  mul_nonneg (by norm_num) (tsum_nonneg fun h => mul_nonneg (by positivity) (hx _))

theorem root_summable (hB : ∀ h, x h ≤ B) (n : ℕ) :
    Summable fun h => (1/2:ℝ)^h * Real.sqrt (x (h+n)) := by
  have hg : Summable fun h : ℕ => (1/2:ℝ)^h := summable_geometric_two
  exact Summable.of_nonneg_of_le (fun h => by positivity)
    (fun h => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hB _)) (by positivity))
    (hg.mul_right (Real.sqrt B))

/-- The square of the shell sum is at most the error. -/
theorem root_square (hx : ∀ h, 0 ≤ x h) (hB : ∀ h, x h ≤ B) (l : ℕ) :
    (∑' h, 2^l * Real.sqrt (x (h + (l-1))) / 2^(h + (l-1)))^2 ≤ error x l := by
  set n := l-1
  have hs := root_summable hB n
  have ht := half_summable hx hB n
  have hl : (2:ℝ)^l ≤ 2 * 2^n := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hS0 : 0 ≤ ∑' h, (1/2:ℝ)^h * Real.sqrt (x (h+n)) := tsum_nonneg fun h => by positivity
  have hT0 : 0 ≤ ∑' h, (1/2:ℝ)^h * x (h+n) :=
    tsum_nonneg fun h => mul_nonneg (by positivity) (hx _)
  have h1 : ∑' h, 2^l * Real.sqrt (x (h+n)) / 2^(h+n) ≤
      2 * ∑' h, (1/2:ℝ)^h * Real.sqrt (x (h+n)) := by
    rw [← tsum_mul_left]
    have hle (h : ℕ) : 2^l * Real.sqrt (x (h+n)) / 2^(h+n) ≤
        2 * ((1/2:ℝ)^h * Real.sqrt (x (h+n))) := by
      rw [div_le_iff₀ (by positivity)]
      calc 2^l * Real.sqrt (x (h+n)) ≤ 2 * 2^n * Real.sqrt (x (h+n)) := by gcongr
        _ = _ := by
          rw [pow_add,one_div,inv_pow]
          field_simp
    exact (Summable.of_nonneg_of_le (fun h => by positivity) hle (hs.mul_left 2)).tsum_le_tsum hle
      (hs.mul_left 2)
  have h2 : ∑' h, (1/2:ℝ)^h * Real.sqrt (x (h+n)) ≤
      2 * Real.sqrt (1 * ((∑' h, (1/2:ℝ)^h * x (h+n)) / 2)) := by
    refine le_geometric zero_le_one (by positivity) fun t ht0 => ?_
    have hle (h : ℕ) : (1/2:ℝ)^h * Real.sqrt (x (h+n)) ≤
        (t/2) * (1/2:ℝ)^h + (t⁻¹/2) * ((1/2:ℝ)^h * x (h+n)) := by
      have h3 : Real.sqrt (x (h+n)) ≤ t/2 + t⁻¹/2 * x (h+n) := by
        have h4 := Real.sq_sqrt (hx (h+n))
        have h5 := sq_nonneg (Real.sqrt (x (h+n)) - t)
        have h6 : t * (t/2 + t⁻¹/2 * x (h+n)) = t^2/2 + x (h+n)/2 := by field_simp
        refine le_of_mul_le_mul_left ?_ ht0
        rw [h6]
        nlinarith
      calc _ ≤ (1/2:ℝ)^h * (t/2 + t⁻¹/2 * x (h+n)) := by gcongr
        _ = _ := by ring
    have hg : Summable fun h : ℕ => (1/2:ℝ)^h := summable_geometric_two
    have h3 := hs.tsum_le_tsum hle ((hg.mul_left _).add (ht.mul_left _))
    rw [(hg.mul_left _).tsum_add (ht.mul_left _),tsum_mul_left,tsum_mul_left,tsum_geometric_two] at h3
    linarith
  have h3 : 0 ≤ ∑' h, 2^l * Real.sqrt (x (h+n)) / 2^(h+n) := tsum_nonneg fun h => by positivity
  calc _ ≤ (2 * (2 * Real.sqrt (1 * ((∑' h, (1/2:ℝ)^h * x (h+n)) / 2))))^2 := by
        refine pow_le_pow_left₀ h3 (h1.trans ?_) 2
        linarith
    _ = error x l := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),error]
      ring

theorem error_summable (hx : ∀ h, 0 ≤ x h) (hs : Summable x) : Summable (error x) := by
  have hg : Summable fun h : ℕ => (1/2:ℝ)^h := summable_geometric_two
  have hshift (h : ℕ) : Summable fun n => x (h+n) := by
    simpa only [add_comm] using (summable_nat_add_iff h).mpr hs
  have hle (h : ℕ) : ∑' n, x (h+n) ≤ ∑' n, x n := by
    have h1 := hs.sum_add_tsum_nat_add h
    have h2 : 0 ≤ ∑ n ∈ Finset.range h, x n := Finset.sum_nonneg fun n _ => hx n
    simp only [add_comm h]
    linarith
  have h0 : 0 ≤ fun p : ℕ × ℕ => (1/2:ℝ)^p.1 * x (p.1+p.2) :=
    fun p => mul_nonneg (by positivity) (hx _)
  have hp : Summable fun p : ℕ × ℕ => (1/2:ℝ)^p.1 * x (p.1+p.2) := by
    rw [summable_prod_of_nonneg h0]
    constructor
    · intro h
      exact (hshift h).mul_left ((1/2:ℝ)^h)
    · have he : (fun h : ℕ => ∑' n, (1/2:ℝ)^h * x (h+n)) = fun h => (1/2:ℝ)^h * ∑' n, x (h+n) :=
        funext fun h => tsum_mul_left
      change Summable fun h : ℕ => ∑' n, (1/2:ℝ)^h * x (h+n)
      rw [he]
      exact Summable.of_nonneg_of_le
        (fun h => mul_nonneg (by positivity) (tsum_nonneg fun n => hx (h+n)))
        (fun h => mul_le_mul_of_nonneg_left (hle h) (by positivity)) (hg.mul_right (∑' n, x n))
  have h1 : Summable fun n => ∑' h, (1/2:ℝ)^h * x (h+n) := hp.prod_symm.prod
  rw [← summable_nat_add_iff 1]
  exact h1.mul_left 8

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
