module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Ordered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Power

/-! Spectators can enter the pair. The two ends have distinct components, so
each of them must be matched to a spectator. The bound has no singularity
between the ends and retains two centers in every spectator row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian NonGaussian.Pairing QFTInfra.Field.CorrelationFunction
open Stress Stress.Geometry Stress.Insertion
open Filter MeasureTheory
open Scaling.Collision (powerKernel)
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B h : ℝ} {v p : Point 2} {n : ℕ}

/-- One real row with poles at both ends. -/
def endRow (Δ : ℝ) (u w : Point 2) (y : Config 2 n) (i : Fin n) : ℝ :=
  1 + radius (y i - u) ^ (-(2 * Δ)) + radius (y i - w) ^ (-(2 * Δ)) +
    ∑ j ∈ Finset.univ.filter (i < ·), radius (y i - y j) ^ (-(2 * Δ))

private theorem power_nonneg (a : ℝ) (x : Point 2) : 0 ≤ radius x ^ a :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

theorem endRow_bounds (Δ : ℝ) (u w : Point 2) (y : Config 2 n) (i : Fin n) :
    1 ≤ endRow Δ u w y i ∧ radius (y i - u) ^ (-(2 * Δ)) ≤ endRow Δ u w y i ∧
      radius (y i - w) ^ (-(2 * Δ)) ≤ endRow Δ u w y i ∧
      ∀ j : Fin n, i < j → radius (y i - y j) ^ (-(2 * Δ)) ≤ endRow Δ u w y i := by
  have h₁ := power_nonneg (-(2 * Δ)) (y i - u)
  have h₂ := power_nonneg (-(2 * Δ)) (y i - w)
  have h₃ : 0 ≤ ∑ j ∈ Finset.univ.filter (i < ·), radius (y i - y j) ^ (-(2 * Δ)) :=
    Finset.sum_nonneg fun _ _ => power_nonneg _ _
  unfold endRow
  refine ⟨by linarith, by linarith, by linarith, fun j hij => ?_⟩
  have h₄ := Finset.single_le_sum (f := fun k => radius (y i - y k) ^ (-(2 * Δ)))
    (fun _ _ => power_nonneg _ _) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
  linarith

/-- All pairings of a word with distinct components at the two ends. -/
theorem word_le (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ M W K Δ) {i j : Fin 2} (hij : i ≠ j)
    (l : Fin n → Fin 2) (y : Config 2 n) (hy : Function.Injective (ends h v p y)) :
    |K (n + 2) (word i j l) (ends h v p y)| ≤
      ((n : ℝ) + 3) ^ (n + 2) * ∏ a, endRow Δ (p - h • v) (p + h • v) y a := by
  obtain ⟨h₀, h₁⟩ := Wick.kernel hν hS hl (word i j l) _ hy
  rw [abs_of_nonneg h₀]
  let x := ends h v p y
  let C := sameColor (word i j l) fun a b => powerKernel Δ (x a) (x b)
  let d : Fin (n + 2) → ℝ := Fin.cons 1 (Fin.cons 1 (endRow Δ (p - h • v) (p + h • v) y))
  have hr (a : Fin n) := endRow_bounds Δ (p - h • v) (p + h • v) y a
  have hC : ∀ a b, 0 ≤ C a b := by
    intro a b
    unfold C sameColor
    split
    · exact power_nonneg _ _
    · exact le_rfl
  have hd : ∀ a, 1 ≤ d a := by
    intro a
    refine Fin.cases le_rfl (fun b => Fin.cases le_rfl (fun c => ?_) b) a
    exact (hr c).1
  have hk (a b : Point 2) : powerKernel Δ a b = radius (b - a) ^ (-(2 * Δ)) := by
    rw [powerKernel, interaction_radius, radius_comm, neg_mul]
  have edge : ∀ a b, a < b → 1 * 1 * C a b ≤ d a * d b := by
    intro a b hab
    rw [one_mul, one_mul]
    have hz : 0 ≤ d a * d b :=
      mul_nonneg (zero_le_one.trans (hd a)) (zero_le_one.trans (hd b))
    have hb₀ := le_mul_of_one_le_left (zero_le_one.trans (hd b)) (hd a)
    have ha₀ := le_mul_of_one_le_right (zero_le_one.trans (hd a)) (hd b)
    unfold C sameColor
    split
    case isFalse => exact hz
    rename_i hc
    change powerKernel Δ (x a) (x b) ≤ _
    rw [hk]
    revert hab hc hb₀ ha₀
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · exact fun hab => (lt_irrefl _ hab).elim
    · refine Fin.cases ?_ (fun b => ?_) b
      · exact fun _ _ _ hc => (hij hc).elim
      · exact fun _ hb₀ _ _ => (hr b).2.1.trans hb₀
    · exact fun hab => (Fin.not_lt_zero _ hab).elim
    · refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
      · exact fun hab => (lt_irrefl _ hab).elim
      · exact fun _ hb₀ _ _ => (hr b).2.2.1.trans hb₀
      · exact fun hab => (Fin.not_lt_zero _ (Fin.succ_lt_succ_iff.mp hab)).elim
      · intro hab _ ha₀ _
        have hs := (hr a).2.2.2 b (Fin.succ_lt_succ_iff.mp (Fin.succ_lt_succ_iff.mp hab))
        rw [radius_comm] at hs
        exact hs.trans ha₀
  refine h₁.trans ?_
  have hw := Wick.weighted_pairs hC (fun _ => zero_le_one)
    (fun a => zero_le_one.trans (hd a)) edge Finset.univ
  rw [Finset.prod_const_one, one_mul] at hw
  refine hw.trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fin.prod_univ_succ, Fin.prod_univ_succ]
  have hn : (((n + 2 : ℕ) : ℝ) + 1) = (n : ℝ) + 3 := by push_cast; ring
  rw [hn]
  simp only [d, Fin.cons_zero, Fin.cons_succ, one_mul]

/-- The determinant at a finite width, including the full strength. -/
theorem pair_near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (l : Fin n → Fin 2) (y : Config 2 n) (hy : Function.Injective (ends h v p y)) :
    |pair K Δ B h v p l y| ≤ |strength Δ B h| * (2 * ((n : ℝ) + 3) ^ (n + 2)) *
      ∏ a, endRow Δ (p - h • v) (p + h • v) y a := by
  have h₀ := word_le hν hS hl (i := 0) (j := 1) (by decide) l y hy
  have h₁ := word_le hν hS hl (i := 1) (j := 0) (by decide) l y hy
  rw [pair, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
