module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Jump
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The bounded initial scales in ratio/arm.md (3) and the common
logarithmic constant in (3)–(4). Only the starting threshold in (4)
is allowed to depend on the span. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Step

open MeasureTheory
open ArmLoss (Good)
open Budget (dyadicLog logb_two_pow)

variable {β : ℝ} [IsBoundaryPhase β]

/-- For a small initial index, compare from A if the final index lies
beyond A. Otherwise both indices belong to a finite interval. -/
private theorem extend_far {b t : ℕ → ℝ} {G : ℕ → Prop} {A : ℕ} {C : ℝ}
    (h : ∀ u v : ℕ, A ≤ u → u < v → G v → b u - t v ≤ (v : ℝ) - u + C) :
    ∃ D : ℝ, ∀ u v : ℕ, u < v → G v → b u - t v ≤ (v : ℝ) - u + D := by
  let I := Finset.range (A+1)
  have mem (k : ℕ) (hk : k ≤ A) : k ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hI : I.Nonempty := ⟨A,mem A le_rfl⟩
  obtain ⟨i,_,hi⟩ := I.exists_max_image b hI
  obtain ⟨j,_,hj⟩ := I.exists_min_image t hI
  let D := max (b i - t j) (b i - b A + C)
  have hd : b i - b A + C ≤ D := le_max_right _ _
  refine ⟨D,?_⟩
  intro u v huv hv
  rcases le_total A u with hu | hu
  · linarith only [h u v hu huv hv,hi A (mem A le_rfl),hd]
  have hb := hi u (mem u hu)
  rcases le_or_gt v A with hv' | hv'
  · have hu' : (u : ℝ) ≤ v := Nat.cast_le.mpr huv.le
    have hd' : b i - t j ≤ D := le_max_left _ _
    linarith only [hb,hj v (mem v hv'),hd',hu']
  · have hu' : (u : ℝ) ≤ A := Nat.cast_le.mpr hu
    linarith only [hb,h A v le_rfl hv' hv,hd,hu']

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ} {δ : ℝ}

private theorem log_ratio (hν : IsFreeBoundaryState β ν) (hp : ∀ x, 0 < P x)
    {u v : ℕ} {k : ℝ} (hk : 0 < k)
    (h : k * visitRatio ν P (2^u) ≤ axialRatio ν P (2^v)) :
    visitLog ν P u - axialLog ν P v ≤ -Real.logb 2 k := by
  have hr := visitRatio_pos hν hp (by positivity : 0 < 2^u)
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (mul_pos hk hr) h
  rw [Real.logb_mul hk.ne' hr.ne'] at hl
  rw [visitLog_eq,axialLog_eq]
  linarith only [hl]

/-- Convert the two unlogged arm comparisons to a single step estimate.
Neither comparison requires a jump at its initial index. -/
theorem of_estimates (hν : IsFreeBoundaryState β ν) (hp : ∀ x, 0 < P x)
    (hδ : 0 < δ)
    (hfar : ∃ k : ℝ, 0 < k ∧ ∃ A : ℕ, ∀ u v : ℕ, A ≤ u → u < v →
      Good (dyadicLog (boxSum ν)) δ v →
        k * ((↑(2^u : ℕ) : ℝ) / ↑(2^v : ℕ)) * visitRatio ν P (2^u) ≤ axialRatio ν P (2^v))
    (hnear : ∃ k : ℝ, 0 < k ∧ ∀ M : ℕ, 0 < M → ∃ B : ℕ, ∀ u v : ℕ,
      B ≤ u → u < v → v ≤ u + M → Good (dyadicLog (boxSum ν)) δ v →
        k * visitRatio ν P (2^u) ≤ axialRatio ν P (2^v)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ArmLoss.Step (dyadicLog (boxSum ν)) (visitLog ν P) (axialLog ν P) δ C := by
  obtain ⟨k,hk,A,hf⟩ := hfar
  obtain ⟨l,hl,hn⟩ := hnear
  obtain ⟨C,hC,hc⟩ := Threshold.compare hν hδ
  have hf' : ∀ u v : ℕ, A ≤ u → u < v → Good (dyadicLog (boxSum ν)) δ v →
      visitLog ν P u - axialLog ν P v ≤ (v : ℝ) - u + (-Real.logb 2 k) := by
    intro u v hu huv hv
    have h := log_ratio hν hp (mul_pos hk (by positivity)) (hf u v hu huv hv)
    rw [Real.logb_mul hk.ne' (by positivity),Real.logb_div (by positivity) (by positivity),
      Nat.cast_pow,Nat.cast_pow,Nat.cast_two,logb_two_pow,logb_two_pow] at h
    linarith only [h]
  obtain ⟨D,hd⟩ := extend_far hf'
  let K := max C (max D (-Real.logb 2 l))
  have h₁ : C ≤ K := le_max_left _ _
  have h₂ : D ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : -Real.logb 2 l ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hC.trans h₁,fun j hj => (hc P j hj).trans h₁,?_,?_⟩
  · exact fun u v huv hv => (hd u v huv hv).trans (add_le_add_right h₂ _)
  · intro M hM
    obtain ⟨B,hB⟩ := hn M hM
    exact ⟨B,fun u v hu huv hspan _ hv =>
      (log_ratio hν hp hl (hB u v hu huv hspan hv)).trans h₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Step
