module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Amplitude
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Sided

/-! A window behind the measured sites, equal to one on a cube, and the size of the
variance of a component summed with it at a record, discovery/front.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory
open Growth
open QFTInfra.Foundation
open QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

theorem exists_window {c : ℝ} (hc : 0 < c) (L : ℕ) : ∃ (φ : RealTest) (M : ℕ),
    IsWindow φ ∧ Behind φ ∧ 1 ≤ M ∧ (∀ y, φ y ≤ 1) ∧ (∀ y, φ y ≠ 0 → ‖y‖ ≤ M) ∧
      ∀ y, -(L:ℝ) ≤ y 0 → y 0 ≤ -(c / 2) → (∀ k : Fin 3, k ≠ 0 → |y k| ≤ (L:ℝ) + 1) → φ y = 1 := by
  let r : ℝ := L + 1
  have hr : 0 < r := by positivity
  let z : Point 2 := Pi.single 0 (-(r + c / 2))
  have hz : z 0 = -(r + c / 2) := Pi.single_eq_same _ _
  let b : ContDiffBump z := ⟨r, r + c / 4, hr, by linarith⟩
  obtain ⟨M, hM⟩ := exists_nat_ge (max 1 (‖z‖ + (r + c / 4)))
  have hs (y : Point 2) (hy : b y ≠ 0) : dist y z < r + c / 4 := by
    have : y ∈ Function.support b := hy
    rwa [b.support_eq] at this
  refine ⟨b.hasCompactSupport.toSchwartzMap b.contDiff, M,
    ⟨fun y => b.nonneg' y, b.hasCompactSupport, fun h => ?_⟩, ⟨c / 4, by positivity, fun y hy => ?_⟩,
    by exact_mod_cast (le_max_left _ _).trans hM, fun y => b.le_one, fun y hy => ?_,
    fun y h1 h2 h3 => b.one_of_mem_closedBall ?_⟩
  · have h1 : b z = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self hr.le)
    have h2 : b z = 0 := congrArg (fun φ : RealTest => φ z) h
    rw [h1] at h2
    exact one_ne_zero h2
  · have h1 := (dist_le_pi_dist y z 0).trans_lt (hs y hy)
    rw [Real.dist_eq, hz] at h1
    linarith [(abs_lt.mp h1).2]
  · have h1 := hs y hy
    have h2 : ‖y‖ ≤ dist y z + ‖z‖ := by
      rw [dist_eq_norm]
      simpa using norm_add_le (y - z) z
    linarith [(le_max_right _ _).trans hM]
  · rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
    intro k
    by_cases hk : k = 0
    · rw [hk, Real.dist_eq, hz, abs_le]
      constructor <;> · unfold r; linarith [Nat.cast_nonneg (α := ℝ) L]
    · rw [show z k = 0 from Pi.single_eq_of_ne hk _, dist_zero_right, Real.norm_eq_abs]
      exact h3 k hk

theorem variance_charge (h : BoundaryState β ν) (i j : Fin N) (S : Finset Site) (f : Site → ℝ) :
    (∫ σ, weightedSpin S f σ i ^ 2 ∂ν.toMeasure) =
      1 / 2 * ∑ x ∈ S, f x * ∑ y ∈ S, f y * charge i j 1 ν (y - x) := by
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  rw [(spinSymmetric_of_isotropic h.isotropic).integral_weightedSpin_sq h.stationary, spinForm,
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Product.Axis.charge_one_eq h]
  field_simp

theorem weighted_le {S Q : Finset Site} {f a : Site → ℝ} (hf : ∀ x, f x ≤ 1)
    (hQ : ∀ x, f x ≠ 0 → x ∈ Q) (ha : ∀ x, 0 ≤ a x) : ∑ x ∈ S, f x * a x ≤ ∑ x ∈ Q, a x := by
  classical
  calc ∑ x ∈ S, f x * a x ≤ ∑ x ∈ S, if x ∈ Q then a x else 0 := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with hx
        · exact mul_le_of_le_one_left (ha x) (hf x)
        · rw [not_not.mp (mt (hQ x) hx), zero_mul]
    _ ≤ _ := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.mp hx).2)
        fun _ _ _ => ha _

/-- The variance of a bounded window at a record. -/
theorem variance_upper (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (hρ' : 2 * ρ ≤ 5 / 2)
    (C₀ : ℝ) {φ : RealTest} (hφ : IsWindow φ) (h1 : ∀ y, φ y ≤ 1) {M : ℕ} (hM : 1 ≤ M)
    (h2 : ∀ y, φ y ≠ 0 → ‖y‖ ≤ M) : ∃ (V : ℝ) (R₀ : ℕ), 0 < V ∧ 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
      IsRecord (double i j ν) ρ C₀ R → variance φ i ν R ≤ V * R ^ 6 * axial i j ν R := by
  have p := profile h hij
  obtain ⟨C, R₁, hR₁, hrec'⟩ := record_multiple h hij hρ C₀ (M := 2 * M) (by omega)
  obtain ⟨B, R₂, hB, hR₂, hb⟩ := bulk_record h hij hρ hρ' C
  refine ⟨1 / 2 * ((2 * M + 1) ^ 3 * (B * (2 * M) ^ 3)), max R₁ R₂, by positivity, by omega,
    fun R hR hrec => ?_⟩
  have hRpos : 0 < R := by omega
  have hR₀ : (0:ℝ) < R := by exact_mod_cast hRpos
  have hbulk := hb (2 * M * R) ((by omega : R₂ ≤ R).trans (Nat.le_mul_of_pos_left _ (by omega)))
    (hrec' R (by omega) hrec)
  obtain ⟨S, -, hS⟩ := exists_sites (N := N) hφ.compact hRpos
  have hQ (x : Site) (hx : weight φ R x ≠ 0) : x ∈ box (M * R) := by
    refine radius_le.mp (radius_le_iff.mpr fun k => ?_)
    have h3 := (norm_le_pi_norm (latticePoint ((R:ℝ)⁻¹) x) k).trans (h2 _ hx)
    have h4 : ‖latticePoint ((R:ℝ)⁻¹) x k‖ = |(x k : ℝ)| / R := by
      simp [latticePoint, div_eq_inv_mul]
    rw [h4, div_le_iff₀ hR₀, ← Int.cast_abs, Int.abs_eq_natAbs] at h3
    exact_mod_cast h3
  have hrow (x : Site) (hx : x ∈ box (M * R)) :
      ∑ y ∈ box (M * R), charge i j 1 ν (y - x) ≤ B * ((2 * M) ^ 3 * R ^ 3) * axial i j ν R := by
    have h3 : ∑ y ∈ box (M * R), charge i j 1 ν (y - x) ≤
        ∑ z ∈ box (2 * M * R), charge i j 1 ν z := by
      rw [← Finset.sum_image (s := box (M * R)) (g := fun y => y - x)
        (f := fun z => charge i j 1 ν z) fun _ _ _ _ he => sub_left_injective he]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => p.charge_nonneg z
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      rw [← radius_le] at hx hy ⊢
      have h4 := radius_add y (-x)
      rw [radius_neg, ← sub_eq_add_neg] at h4
      calc _ ≤ _ := h4
        _ ≤ M * R + M * R := Nat.add_le_add hy hx
        _ = _ := by ring
    refine (h3.trans hbulk).trans ?_
    push_cast
    rw [mul_pow ((2:ℝ) * M)]
    exact mul_le_mul_of_nonneg_left (p.anti (Nat.le_mul_of_pos_left _ (by omega))) (by positivity)
  have hcard : ((box (M * R)).card : ℝ) ≤ (2 * M + 1) ^ 3 * R ^ 3 := by
    rw [Product.card_box, ← mul_pow]
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have : (1:ℝ) ≤ R := by exact_mod_cast hRpos
    linarith
  have hg := p.pos R
  have hw₀ (x : Site) : 0 ≤ weight φ R x := hφ.nonneg _
  have hw₁ (x : Site) : weight φ R x ≤ 1 := h1 _
  have h5 : ∑ x ∈ S, weight φ R x * ∑ y ∈ S, weight φ R y * charge i j 1 ν (y - x) ≤
      ∑ x ∈ box (M * R), ∑ y ∈ box (M * R), charge i j 1 ν (y - x) := by
    refine (weighted_le hw₁ hQ fun x => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hw₀ y) (p.charge_nonneg _)).trans ?_
    exact Finset.sum_le_sum fun x _ => weighted_le hw₁ hQ fun y => p.charge_nonneg _
  have h6 := Finset.sum_le_card_nsmul _ _ _ hrow
  rw [nsmul_eq_mul] at h6
  have h7 := mul_le_mul_of_nonneg_right hcard
    (by positivity : 0 ≤ B * ((2 * M) ^ 3 * R ^ 3) * axial i j ν R)
  unfold variance
  simp only [hS]
  rw [variance_charge h i j]
  linarith [h5.trans (h6.trans h7)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
