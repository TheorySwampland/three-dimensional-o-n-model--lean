module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Space.Shell

/-! Strong prediction of a normalized shell, arrival/flux.md (1). First read each
site against the Laplace window at the far scale. The summable costs then move
this Laplace window to a fixed multiple of the observed box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

open Ratio (wave against rest rest_tendsto interval_le_rest)
open Duration (unit two)
open Combine (IsShell)

variable {k l : Fin N} {C : ℝ}

/-- The normalization of a magnetic window is independent of its colour plane. -/
theorem shell_unit (h : BoundaryState β ν) {W : Window} {R : ℕ}
    (hW : IsShell i j ν (1 / 16) (1 / 8) C R W) :
    two k l ν (unit 0) W = 1 := by
  have h1 := hW.unit
  rw [Constant.two_charge h] at h1 ⊢
  simp only [Growth.charge_one h.stationary h.isotropic] at h1 ⊢
  exact h1

theorem shell_reading (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j) (hkl : k ≠ l)
    (hq : Combine.Quadratic ν) (C : ℝ) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ η : ℝ, 0 < η → ∃ M m₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ m + M,
      ∀ W, IsShell i j ν (1 / 16) (1 / 8) C (2 ^ n) W → ∃ r : ℝ, |r| ≤ Λ ∧
        ∀ U : SpinConfiguration N → ℂ, Continuous U →
          (∀ σ τ, Set.EqOn σ τ (box (2 ^ m) : Set Site) → U σ = U τ) →
            |against k l ν U W - r * against k l ν U (wave n)| ≤ η * √(2 ^ m * square ν U) := by
  obtain ⟨τ, hτ, ht⟩ := Near.two_lower hN h hkl hq
  obtain ⟨a, ha⟩ := eventually_atTop.mp ht
  obtain ⟨H, hH, b, hb⟩ := shells hN h hij hq C
  have hHp : 0 < H := by linarith
  refine ⟨τ⁻¹, by positivity, fun η hη => ?_⟩
  obtain ⟨M, m₀, hnear⟩ := near hN h hkl hq (1 / 16) (1 / 8) (η / H)
    (by norm_num) (by positivity)
  refine ⟨M, m₀ + a + b, fun m hm n hn W hW => ?_⟩
  set T := two k l ν (unit 0) (wave n)
  have hT : τ ≤ T := ha n (by omega)
  refine ⟨two k l ν (unit 0) W / T, ?_, fun U hU hl => ?_⟩
  · rw [shell_unit h hW, one_div, abs_of_pos (inv_pos.mpr (hτ.trans_le hT))]
    exact inv_anti₀ hτ hT
  set V := Far.part hkl U
  have hV := part_local hkl hU hl
  rw [← against_part h hkl hU, ← against_part h hkl hU]
  have he : against k l ν V W - two k l ν (unit 0) W / T * against k l ν V (wave n) =
      ∑ x ∈ W.support, W x * (against k l ν V (unit x) - charge k l 1 ν x / T *
        against k l ν V (wave n)) := by
    rw [Near.against_sum hV.continuous, Constant.two_charge h, Finsupp.sum, Finsupp.sum, sum_div,
      sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ x ∈ W.support, W x * (η / H * √(2 ^ m * square ν V) / 2 ^ n) := by
        refine sum_le_sum fun x hx => ?_
        rw [abs_mul, abs_of_nonneg (hW.nonneg x)]
        obtain ⟨hx1, hx2⟩ := hW.support x (Finsupp.mem_support_iff.mp hx)
        exact mul_le_mul_of_nonneg_left (hnear m (by omega) n hn V hV x hx1 hx2) (hW.nonneg x)
    _ ≤ H * 2 ^ n * (η / H * √(2 ^ m * square ν V) / 2 ^ n) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hb n (by omega) W hW).total (by positivity)
    _ = η * √(2 ^ m * square ν V) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (square_part h hkl hU) (by positivity))) hη.le

/-- Uniform response of the Laplace window to the observed box. -/
theorem move_reading (h : BoundaryState β ν) (hkl : k ≠ l) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ m + 4, ∀ U : SpinConfiguration N → ℂ, Continuous U →
      (∀ σ τ, Set.EqOn σ τ (box (2 ^ m) : Set Site) → U σ = U τ) →
        |against k l ν U (wave n) - against k l ν U (wave (m + 4))| ≤ ε * √(2 ^ m * square ν U) := by
  obtain ⟨μ, K, h0, hs, hK, hread⟩ := exists_reading h hkl
  have ht : ∀ᶠ m : ℕ in atTop, rest μ (m + 4) < ε ^ 2 / (K + 1) :=
    ((rest_tendsto μ).comp (tendsto_add_atTop_nat 4)).eventually (gt_mem_nhds (by positivity))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp ht
  refine ⟨m₀, fun m hm n hn U hU hl => ?_⟩
  have h1 := (interval_le_rest h0 hs (m + 4) n).trans (hm₀ m hm).le
  have h2 : K * (∑ z ∈ Ico (m + 4) n, μ z) ≤ ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at h1
    linarith [sum_nonneg (s := Ico (m + 4) n) (fun z _ => h0 z)]
  refine (hread _ m hU hl _ n le_rfl hn).trans ?_
  have h3 : √(K * 2 ^ m * ∑ z ∈ Ico (m + 4) n, μ z) ≤ ε * √(2 ^ m) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity), mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ m), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-- The single far reading with all other insertions in an inner box. -/
theorem fixed_reading (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j) (hkl : k ≠ l)
    (hq : Combine.Quadratic ν) (C : ℝ) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ η : ℝ, 0 < η → ∃ M m₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ m + M,
      ∀ W, IsShell i j ν (1 / 16) (1 / 8) C (2 ^ n) W → ∃ r : ℝ, |r| ≤ Λ ∧
        ∀ U : SpinConfiguration N → ℂ, Continuous U →
          (∀ σ τ, Set.EqOn σ τ (box (2 ^ m) : Set Site) → U σ = U τ) →
            |against k l ν U W - r * against k l ν U (wave (m + 4))| ≤ η * √(2 ^ m * square ν U) := by
  obtain ⟨Λ, hΛ, hread⟩ := shell_reading hN h hij hkl hq C
  refine ⟨Λ, hΛ, fun η hη => ?_⟩
  obtain ⟨M, m₀, hM⟩ := hread (η / 2) (by positivity)
  obtain ⟨a, ha⟩ := move_reading h hkl (ε := η / (2 * Λ)) (by positivity)
  refine ⟨M + 4, a + m₀, fun m hm n hn W hW => ?_⟩
  obtain ⟨r, hr, hU⟩ := hM m (by omega) n (by omega) W hW
  refine ⟨r, hr, fun U hc hl => ?_⟩
  refine (abs_sub_le _ (r * against k l ν U (wave n)) _).trans ?_
  rw [← mul_sub, abs_mul]
  refine (add_le_add (hU U hc hl)
    (mul_le_mul hr (ha m (by omega) n (by omega) U hc hl) (abs_nonneg _) hΛ.le)).trans_eq ?_
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
