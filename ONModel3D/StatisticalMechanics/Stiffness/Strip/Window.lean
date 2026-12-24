module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Threshold
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Newton
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Partition
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Unique
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The magnetic window of a bounded source has a bounded second moment, uniformly in
the scale. The source is compared with a smooth one, since the two-point function on
the axis orthogonal to the magnetization is nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample Within Source)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n L : ℕ}

theorem exists_cover_test (L : ℕ) : ∃ h : RealTest, Within (L + 1) h ∧ (∀ x, 0 ≤ h x) ∧
    ∀ x, (∀ i, |(x i : ℝ)| ≤ (L:ℝ)) → h x = 1 := by
  obtain ⟨n, h, ψ, hP⟩ := Compact.exists_partition one_pos le_rfl L
  have e (x) : (∑ j, h j) x = ∑ j, h j x := by
    rw [sum_apply]
  refine ⟨∑ j, h j, fun x hx => ?_, fun x => ?_, fun x hx => ?_⟩
  · rw [e]
    exact Finset.sum_eq_zero fun j _ => hP.within j x hx
  · rw [e]
    exact Finset.sum_nonneg fun j _ => hP.nonneg j x
  · rw [e]
    exact hP.sum_one x hx

theorem inner_difference (E : Axes N) (v : Spin N) :
    ⟪E.q - E.p, v.val⟫_ℝ = √2 * ⟪(Compact.cross E).val, v.val⟫_ℝ := by
  change _ = √2 * ⟪(√2)⁻¹ • (E.q - E.p), v.val⟫_ℝ
  rw [real_inner_smul_left, mul_inv_cancel_left₀ (by positivity)]

/-- The second moment of the magnetic window. -/
theorem exists_window_bound (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℕ in atTop, ∀ g : Site → ℝ, (∀ x, |g x| ≤ 1) →
      ∫ σ, (∑ y ∈ box (L * R), g y * ⟪E.q - E.p, (σ y).val⟫_ℝ) ^ 2 ∂ν.toMeasure ≤ C * (R:ℝ) ^ 5 := by
  obtain ⟨e, he, hs, hu⟩ := Compact.exists_direction hβ hν ha
  have hm : 0 < spontaneousMagnetization N β := by
    refine lt_of_le_of_ne (spontaneousMagnetization_mem_Icc N β).1 fun h => ?_
    have h2 := ha.positive
    rw [he, ← h, zero_smul, inner_zero_right] at h2
    exact lt_irrefl _ h2
  obtain ⟨A, hA, -⟩ := existsUnique_spinAmplitude E.two_le hβ hν (hasSpinSymbols hβ hν) e hm he
  obtain ⟨h, hh, hh0, hh1⟩ := exists_cover_test L
  let I := A * QuantumFieldTheory.SpinField.OrderedPhase.newtonPair h h
  have hlim := Compact.tendsto_pair_sum hβ hν ha he hA hh hh
  let κ (x y : Site) : ℝ := ∫ σ, kernel β 0 (amplitude E.p σ) x y ∂ν.toMeasure
  have hκ (x y) : 0 ≤ κ x y := integral_nonneg fun σ => kernel_nonneg hβ.le le_rfl (amplitude_nonneg' _ _) x y
  refine ⟨2 * (|I| + 1), by positivity, ?_⟩
  filter_upwards [hlim.eventually_lt_const (lt_add_one I), eventually_ge_atTop 1] with R hR hR1 g hg
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR1
  have hc (y : Site) : Continuous fun σ : SpinConfiguration N => ⟪(Compact.cross E).val, (σ y).val⟫_ℝ :=
    Span.continuous_coordinate _ y
  have hi (x y : Site) : Integrable (fun σ : SpinConfiguration N => ⟪(Compact.cross E).val, (σ x).val⟫_ℝ *
      ⟪(Compact.cross E).val, (σ y).val⟫_ℝ) ν.toMeasure :=
    ((hc x).mul (hc y)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpair (x y : Site) : ∫ σ, ⟪(Compact.cross E).val, (σ x).val⟫_ℝ *
      ⟪(Compact.cross E).val, (σ y).val⟫_ℝ ∂ν.toMeasure = κ x y :=
    (kernelMean hβ hν ha _ (norm_eq_of_mem_sphere (Compact.cross E)) (Compact.inner_cross ha) x y).symm
  have e1 (σ : SpinConfiguration N) : (∑ y ∈ box (L * R), g y * ⟪E.q - E.p, (σ y).val⟫_ℝ) ^ 2 =
      ∑ x ∈ box (L * R), ∑ y ∈ box (L * R), 2 * (g x * g y) *
        (⟪(Compact.cross E).val, (σ x).val⟫_ℝ * ⟪(Compact.cross E).val, (σ y).val⟫_ℝ) := by
    simp only [inner_difference]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have h2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt zero_le_two
    linear_combination (g x * g y * ⟪(Compact.cross E).val, (σ x).val⟫_ℝ *
      ⟪(Compact.cross E).val, (σ y).val⟫_ℝ) * h2
  simp only [e1]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hi x y).const_mul _]
  simp only [integral_finsetSum _ fun y _ => (hi _ y).const_mul _, integral_const_mul, hpair]
  have hsub : box (L * R) ⊆ box ((L + 1) * R) := fun x hx => by
    rw [Pressure.box_mem_iff] at hx ⊢
    intro j
    have := hx j
    push_cast at this ⊢
    have hR2 : (0:ℤ) ≤ R := by positivity
    constructor <;> nlinarith [this.1, this.2]
  have hone (x : Site) (hx : x ∈ box (L * R)) : sample R h x = 1 := by
    refine hh1 _ fun i => ?_
    rw [Pressure.box_mem_iff] at hx
    have h2 : |(x i : ℝ)| ≤ L * R := by
      rw [abs_le]
      exact_mod_cast hx i
    rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
    exact h2
  have h3 : ∑ x ∈ box (L * R), ∑ y ∈ box (L * R), 2 * (g x * g y) * κ x y ≤
      2 * ∑ x ∈ box (L * R), ∑ y ∈ box (L * R), κ x y := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (hκ x y)
    have h4 : g x * g y ≤ 1 := (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hg x)).trans (hg y))
    linarith
  have h5 : ∑ x ∈ box (L * R), ∑ y ∈ box (L * R), κ x y ≤
      ∑ x ∈ box ((L + 1) * R), ∑ y ∈ box ((L + 1) * R), sample R h x * sample R h y * κ x y := by
    have hn (x y) : 0 ≤ sample R h x * sample R h y * κ x y :=
      mul_nonneg (mul_nonneg (hh0 _) (hh0 _)) (hκ x y)
    refine le_trans (Finset.sum_le_sum fun x hx => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun x _ _ => Finset.sum_nonneg fun y _ => hn x y)
    refine le_trans (Finset.sum_le_sum fun y hy => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun y _ _ => hn x y)
    rw [hone x hx, hone y hy, one_mul, one_mul]
  have h6 : ∑ x ∈ box ((L + 1) * R), ∑ y ∈ box ((L + 1) * R), sample R h x * sample R h y * κ x y ≤
      (|I| + 1) * (R:ℝ) ^ 5 := by
    simp only [κ, Compact.integral_kernel_eq hβ hν ha]
    have h7 := (div_lt_iff₀ (by positivity)).mp hR
    refine h7.le.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [le_abs_self I]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
