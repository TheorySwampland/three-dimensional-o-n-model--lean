module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Degree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Band

/-!
# The current has degree two on windows above the plane

The averaged bond is close to the smeared limit kernel, and it is
bounded by the radial norm of the contracted windows. The two estimates
give the degree two of the limit kernel with one constant.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress (magneticExtension)
open Stress.Insertion.Radial (flow)
open Stress.Shear.Positive (Magnetic)
open Stress.Shear.Net.Window (radial Exterior)
open Stress.Fixed.Gap.Screen.Flow (card_ge)
open Current.Lattice.Bound (IsLimit)
open Stress.Multiple.Expansion.Window (Block placeTest placeTest_compact placeTest_support)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ e m : ℝ} {ρ s a b : Spacing}
    {ι : Type} {I : Finset ι} {c : ι → ℝ} {d : ι → Block} {i : Fin 3} {α β : ℕ → Spacing}
    {G : Mixed} {g : Block}

theorem cube_near (h : b.val = ρ.val * a.val) (ha : a.val ≤ 1 / 48) {x : Site}
    (hx : x ∈ box (cubeSize a)) :
    location b (below (depth a) + x) ∈ Metric.closedBall (ρ.val • cubeCenter) ρ.val := by
  have hρ : 0 < ρ.val := ρ.property
  have ha₀ : 0 < a.val := a.property
  have hd := depth_mul a
  have hs := cubeSize_mul a
  rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg hρ.le]
  intro j
  have h₂ : a.val * |(x j : ℝ)| ≤ 1 / 24 := by
    have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx j)
    have h₃ : |(x j : ℝ)| ≤ cubeSize a :=
      abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    exact (mul_le_mul_of_nonneg_left h₃ ha₀.le).trans hs
  have h₄ : |a.val * ((below (depth a) + x) j : ℝ) - cubeCenter j| ≤ 1 := by
    have h₅ : |a.val * (x j : ℝ)| ≤ 1 / 24 := by rwa [abs_mul, abs_of_pos ha₀]
    rw [abs_le] at h₅ ⊢
    by_cases hj : j = 0
    · subst j
      simp only [below, cubeCenter, Pi.add_apply, Pi.single_eq_same, Int.cast_add, Int.cast_neg,
        Int.cast_natCast, mul_add, mul_neg]
      constructor <;> linarith [h₅.1, h₅.2, hd.1, hd.2]
    · simp only [below, cubeCenter, Pi.add_apply, Pi.single_eq_of_ne hj, zero_add, sub_zero]
      constructor <;> linarith [h₅.1, h₅.2]
  change |b.val * ((below (depth a) + x) j : ℝ) - ρ.val * cubeCenter j| ≤ ρ.val
  rw [h, mul_assoc, ← mul_sub, abs_mul, abs_of_pos hρ]
  exact mul_le_of_le_one_right hρ.le h₄

/-- The factor of the units does not change the limit of a reading. -/
theorem reading_unit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hα : Vanishing α) (hβ : Vanishing β)
    (hr : ∀ k, (α k).val = ρ.val * (β k).val) {A : ℕ → Set Site} {t : ℝ} (he : 0 < e)
    (hn : ∀ᶠ k in atTop, ∀ p ∈ A k, |reading ν S z (α k) g i p - t| ≤ e / 2) (n : ℕ) :
    ∀ᶠ k in atTop, ∀ p ∈ A k, |((ρ.val ^ (-Δ)) / ((z (α k)).val / (z (β k)).val)) ^ n *
      reading ν S z (α k) g i p - t| ≤ e := by
  have hρ : 0 < ρ.val ^ (-Δ) := Real.rpow_pos_of_pos ρ.property _
  have h₁ : Tendsto (fun k => ((ρ.val ^ (-Δ)) / ((z (α k)).val / (z (β k)).val)) ^ n) atTop
      (𝓝 1) := by
    have hu := (unit_power hν hS h hβ hα hr 1)
    simp only [pow_one] at hu
    have hq := ((tendsto_const_nhds (x := ρ.val ^ (-Δ))).div hu hρ.ne').pow n
    rw [div_self hρ.ne', one_pow] at hq
    exact hq
  have h₂ : Tendsto (fun k => |((ρ.val ^ (-Δ)) / ((z (α k)).val / (z (β k)).val)) ^ n - 1| *
      (|t| + e)) atTop (𝓝 0) := by
    have hq := ((h₁.sub_const 1).abs).mul_const (|t| + e)
    rwa [sub_self, abs_zero, zero_mul] at hq
  filter_upwards [hn, h₂.eventually_le_const (half_pos he)] with k h₃ h₄ p hp
  have h₅ := h₃ p hp
  set r := reading ν S z (α k) g i p
  set κ := ((ρ.val ^ (-Δ)) / ((z (α k)).val / (z (β k)).val)) ^ n
  have h₆ : |r| ≤ |t| + e := by
    have := abs_add_le (r - t) t
    rw [sub_add_cancel] at this
    linarith
  have h₇ : κ * r - t = (κ - 1) * r + (r - t) := by ring
  rw [h₇]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h₈ := mul_le_mul_of_nonneg_left h₆ (abs_nonneg (κ - 1))
  linarith

/-- The averaged bond sees at least the smeared kernel at the origin. -/
theorem combine_lower (hS : IsRawField S) (h : b.val = ρ.val * a.val) (hs : s.val = ρ.val⁻¹)
    (ha : a.val ≤ 1 / 48) (hd : ∀ j, (d j).compact) {t : ι → ℝ}
    (hn : ∀ j ∈ I, ∀ p, location b p ∈ Metric.closedBall (ρ.val • cubeCenter) ρ.val →
      |((ρ.val ^ (-Δ)) / ((z b).val / (z a).val)) ^ (d j).n *
        reading ν S z b ((d j).place Δ one (ρ.val • cubeCenter)) i p - t j| ≤ e) :
    (ρ.val / 48) ^ 2 * (|∑ j ∈ I, c j * t j| - (∑ j ∈ I, |c j|) * e) ≤
      |response ν S z (combine I c fun j => (d j).place Δ s cubeCenter) a i| := by
  let κ := (ρ.val ^ (-Δ)) / ((z b).val / (z a).val)
  let X (p : Site) := ∑ j ∈ I, c j * κ ^ (d j).n *
    reading ν S z b ((d j).place Δ one (ρ.val • cubeCenter)) i p
  let ℓ := ∑ j ∈ I, c j * t j
  let m := |ℓ| - (∑ j ∈ I, |c j|) * e
  rcases le_or_gt m 0 with hm | hm
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hm).trans (abs_nonneg _)
  have hX (p : Site) (hp : location b p ∈ Metric.closedBall (ρ.val • cubeCenter) ρ.val) :
      |X p - ℓ| ≤ (∑ j ∈ I, |c j|) * e := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [mul_assoc, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hn j hj p hp) (abs_nonneg _)
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * ℓ = |ℓ| := by
    rcases le_total 0 ℓ with h₀ | h₀
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg h₀]⟩
    · exact ⟨-1, by simp, by rw [neg_one_mul, abs_of_nonpos h₀]⟩
  have hρ₀ : 0 < ρ.val := ρ.property
  have ha₀ : 0 < a.val := a.property
  have hr : 1 / 48 ≤ a.val * (cubeSize a : ℝ) := by
    have h₁ : 1 / (24 * a.val) < (cubeSize a : ℝ) + 1 := Nat.lt_floor_add_one _
    have h₂ := mul_lt_mul_of_pos_left h₁ ha₀
    have h₃ : a.val * (1 / (24 * a.val)) = 1 / 24 := by field_simp
    rw [h₃] at h₂
    linarith
  have hr₀ : 0 < (cubeSize a : ℝ) := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hr) ha₀.le
  have h₁ : (cubeSize a : ℝ) ^ 3 * m ≤ σ * ∑ x ∈ box (cubeSize a), X (below (depth a) + x) := by
    rw [Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_right (card_ge (cubeSize a)) hm.le).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun x hx => ?_
    have h₂ := hX _ (cube_near h ha hx)
    have h₃ : |σ * (X (below (depth a) + x) - ℓ)| ≤ (∑ j ∈ I, |c j|) * e := by
      rwa [abs_mul, hσ, one_mul]
    have h₄ := (abs_le.mp h₃).1
    rw [mul_sub, hσ'] at h₄
    change |ℓ| - _ ≤ _
    linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (cubeSize a : ℝ)⁻¹ * b.val ^ 2 by positivity)
  have h₃ : (cubeSize a : ℝ)⁻¹ * b.val ^ 2 * ((cubeSize a : ℝ) ^ 3 * m) =
      (ρ.val * (a.val * cubeSize a)) ^ 2 * m := by
    rw [h]
    field_simp
  rw [h₃] at h₂
  have h₄ : (ρ.val / 48) ^ 2 * m ≤ (ρ.val * (a.val * cubeSize a)) ^ 2 * m := by
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) hm.le
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hr hρ₀.le
  refine h₄.trans (h₂.trans ?_)
  rw [combine_sum hS z h hs Δ cubeCenter hd]
  refine (le_abs_self _).trans_eq ?_
  rw [mul_left_comm, abs_mul σ, hσ, one_mul]

theorem Above.place {f : RealTest} (hf : Above f) (Δ : ℝ) : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
    ∀ s : Spacing, s.val = ρ⁻¹ → Above (placeTest Δ s cubeCenter f) := by
  obtain ⟨m, hm, h⟩ := hf.1.exists_forall_le' (f := fun y : Point 2 => y 0)
    (continuous_apply 0).continuousOn hf.2
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (half_pos hm))] with ρ hρ hρ' s hs
  have hρ₀ : 0 < ρ := hρ
  refine ⟨placeTest_compact _ _ _ hf.1, fun y hy => ?_⟩
  obtain ⟨u, hu, rfl⟩ := placeTest_support Δ s cubeCenter hf.1 hy
  have h₁ := h u hu
  change 0 < s.val * u 0 + cubeCenter 0
  have h₂ : cubeCenter 0 = -2 := Pi.single_eq_same _ _
  have h₃ : 2 < ρ⁻¹ * u 0 := by
    rw [← div_eq_inv_mul, lt_div_iff₀ hρ₀]
    linarith
  rw [h₂, hs]
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
