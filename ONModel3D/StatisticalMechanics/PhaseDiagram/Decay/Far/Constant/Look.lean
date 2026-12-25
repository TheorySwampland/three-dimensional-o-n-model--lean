module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Row
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle.Size

/-! The readings of the two parts of a far Laplace window by a box are multiples of the
reading of the whole window, from the strong prediction at single points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant

open Finset Filter MeasureTheory
open Duration (Window window windowed two unit continuous_window unit_nonneg)
open Ratio (IsSource IsLocal wave bump against abs_wave_le)
open Ratio.Far (wave_support)
open Settle (two_box)
open QuantumFieldTheory.SpinField.OrderedPhase.Flat (curvature curvature_nonneg)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem unit_source (r : ℕ) : IsSource (unit 0) r where
  nonneg := unit_nonneg 0
  total := by simp [unit]
  support := Finsupp.support_single_subset.trans (by simp [box])

theorem two_charge (h : Threshold.BoundaryState β ν) (w : Window) :
    two i j ν (unit 0) w = w.sum fun x c => c * charge i j 1 ν x := by
  rw [← Triangle.against_source, Near.against_sum (continuous_window i j _)]
  simp only [Near.against_charge h]

/-- A part of a far window is read like a bounded multiple of the window. -/
theorem half_reading (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ ε : ℝ, 0 < ε → ∃ M m₀ : ℕ, ∀ m ≥ m₀,
      ∀ n ≥ m + M, ∀ s : Bool, ∃ l : ℝ, |l| ≤ Λ ∧ ∀ U : SpinConfiguration N → ℂ, Continuous U →
        (∀ σ τ, Set.EqOn σ τ (box (2 ^ m) : Set Site) → U σ = U τ) →
          |against i j ν U (half s n) - l * against i j ν U (wave n)| ≤
            ε * √(2 ^ m * square ν U) := by
  obtain ⟨τ, hτ, ht⟩ := Near.two_lower hN h hij hq
  obtain ⟨n₀, ht⟩ := eventually_atTop.mp ht
  obtain ⟨K, hK, hk⟩ := half_total
  have hC := curvature_nonneg bump
  refine ⟨36000000 * curvature bump / τ, by positivity, fun ε hε => ?_⟩
  obtain ⟨M, m₀, hnear⟩ := near hN h hij hq (1 / 2) 8 (ε / K) (by norm_num) (by positivity)
  refine ⟨M + 4, m₀ + n₀, fun m hm n hn s => ?_⟩
  set T := two i j ν (unit 0) (wave n) with hT
  have hT0 : τ ≤ T := ht n (by omega)
  have hTp : 0 < T := hτ.trans_le hT0
  refine ⟨two i j ν (unit 0) (half s n) / T, ?_, fun U hU hl => ?_⟩
  · have hs : (half s n).support ⊆ box (2 ^ (n + 2)) := fun x hx =>
      wave_support n (Finsupp.mem_support_iff.mpr (half_support (Finsupp.mem_support_iff.mp hx)))
    have hle (x : Site) : half s n x ≤ 3 * curvature bump / 4 ^ n := by
      refine le_trans ?_ (abs_wave_le n x)
      rw [half_apply]
      refine max_le ?_ (abs_nonneg _)
      cases s
      exacts [neg_le_abs _, le_abs_self _]
    have h1 := two_box h hij (unit_source 0) (k := n + 2) (Nat.zero_le _) (half_nonneg s n) hs hle
    have e : 750000 * (3 * curvature bump / 4 ^ n) * 4 ^ (n + 2) = 36000000 * curvature bump := by
      rw [pow_add]; field_simp; ring
    rw [e] at h1
    rw [abs_div, abs_of_nonneg h1.1, abs_of_pos hTp]
    exact div_le_div₀ (by positivity) h1.2 hτ hT0
  · set V := part hij U
    have hV := part_local hij hU hl
    rw [← against_part h hij hU, ← against_part h hij hU]
    have h2 : against i j ν V (half s n) - two i j ν (unit 0) (half s n) / T * against i j ν V (wave n) =
        ∑ x ∈ (half s n).support, half s n x *
          (against i j ν V (unit x) - charge i j 1 ν x / T * against i j ν V (wave n)) := by
      rw [Near.against_sum hV.continuous, two_charge h, Finsupp.sum, Finsupp.sum, sum_div, sum_mul,
        ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [h2]
    have h0 := Real.sqrt_nonneg (2 ^ m * square ν V)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ x ∈ (half s n).support, half s n x * (ε / K * √(2 ^ m * square ν V) / 2 ^ n) := by
          refine sum_le_sum fun x hx => ?_
          rw [abs_mul, abs_of_nonneg (half_nonneg s n x)]
          obtain ⟨g1, g2⟩ := half_shell (s := s) (n := n) (by omega) (Finsupp.mem_support_iff.mp hx)
          exact mul_le_mul_of_nonneg_left (hnear m (by omega) n (by omega) V hV x g1 g2)
            (half_nonneg s n x)
      _ = total (half s n) * (ε / K * √(2 ^ m * square ν V) / 2 ^ n) := by rw [← sum_mul]; rfl
      _ ≤ K * 2 ^ n * (ε / K * √(2 ^ m * square ν V) / 2 ^ n) :=
          mul_le_mul_of_nonneg_right (hk s n) (by positivity)
      _ = ε * √(2 ^ m * square ν V) := by field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hε.le
          exact mul_le_mul_of_nonneg_left (square_part h hij hU) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant
end
