module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Definition

/-!
# Nearest-distance bounds in lattice units

A bond current contributes the inverse square of its nearest distance and
a spin contributes the root-mean-square magnetization of a cube of that
size. The estimate is uniform in all distances, without a scaling limit.
In particular the longitudinal measurement of two bonds is bounded.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Screen.Flow (atom atom_local atom_shift)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- A basic insertion without physical units. -/
@[expose] def raw : Base → Observable
  | .inl i => fun σ => (σ 0).val i
  | .inr i => atom i

/-- The cost of a basic insertion at nearest distance d. -/
@[expose] def rate (ν : ProbabilityMeasure (SpinConfiguration 2)) : Base → ℕ → ℝ
  | .inl _, d => Real.sqrt (boxSum ν d / (d : ℝ) ^ 3)
  | .inr _, d => ((d : ℝ) ^ 2)⁻¹

theorem raw_bounded (b : Base) : IsBoundedObservable (raw b) := by
  cases b with
  | inl i => exact coordinate_bounded 0 i
  | inr i => exact (atom_local i).bounded

theorem raw_support (b : Base) : DependsOn (raw b) (box 1 : Set Site) := by
  intro σ τ h
  cases b with
  | inl i => simp only [raw, h 0 (mem_box_norm.mpr (by simp))]
  | inr i => exact (atom_local i).depends h

theorem rate_nonneg (ν : ProbabilityMeasure (SpinConfiguration 2)) (b : Base) (d : ℕ) :
    0 ≤ rate ν b d := by
  cases b with
  | inl _ => exact Real.sqrt_nonneg _
  | inr _ => exact inv_nonneg.mpr (sq_nonneg _)

private theorem magnetization_step (hν : IsFreeBoundaryState betaChi ν) {q d N : ℕ}
    (hq : 1 ≤ q) (hqd : q ≤ d) (hd : d ≤ N * q) :
    Real.sqrt (boxSum ν q / (q : ℝ) ^ 3) ≤
      Real.sqrt ((N : ℝ) ^ 3) * Real.sqrt (boxSum ν d / (d : ℝ) ^ 3) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hd' : (0 : ℝ) < d := by exact_mod_cast hq.trans hqd
  have hX : 0 ≤ boxSum ν d := zero_le_one.trans (Threshold.one_le_boxSum hν d)
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : (d : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 * (q : ℝ) ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hd'.le (by exact_mod_cast hd) 3
  calc
    _ ≤ boxSum ν d * ((N : ℝ) ^ 3 * (q : ℝ) ^ 3) :=
      mul_le_mul (Threshold.boxSum_mono hν hqd) hp (by positivity) hX
    _ = _ := by ring

private theorem one_le_magnetization (hν : IsFreeBoundaryState betaChi ν) {d N : ℕ}
    (hd : 1 ≤ d) (hN : d ≤ N) :
    1 ≤ Real.sqrt ((N : ℝ) ^ 3) * Real.sqrt (boxSum ν d / (d : ℝ) ^ 3) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← Real.sqrt_mul (by positivity), Real.one_le_sqrt, ← mul_div_assoc,
    le_div_iff₀ (by positivity), one_mul]
  exact (pow_le_pow_left₀ hd'.le (Nat.cast_le.mpr hN) 3).trans
    (le_mul_of_one_le_right (by positivity) (Threshold.one_le_boxSum hν d))

private theorem spin_raw (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist) :
    ∃ A : ℝ, 0 < A ∧ ∀ i : Fin 2, (∀ q d : ℕ, 1 ≤ q → q ≤ d → d ≤ 80 * q →
      prediction (raw (.inl i)) q ≤ A * rate ν (.inl i) d) ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ 80 → ∀ σ, |raw (.inl i) σ| ≤ A * rate ν (.inl i) d := by
  obtain ⟨A, hA, ha⟩ := oneArmPrediction hν ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  have h₁ (i : Fin 2) (σ : SpinConfiguration 2) : |raw (.inl i) σ| ≤ 1 :=
    (Real.norm_eq_abs _).symm.trans_le
      ((PiLp.norm_apply_le (σ 0).val i).trans_eq (norm_eq_of_mem_sphere _))
  let H := Real.sqrt (((80 : ℕ) : ℝ) ^ 3)
  have hH : 0 < H := Real.sqrt_pos.mpr (by positivity)
  have hN₀ : 0 ≤ Real.sqrt ((N : ℝ) ^ 3) := Real.sqrt_nonneg _
  refine ⟨(A + Real.sqrt ((N : ℝ) ^ 3) + 1) * H, by positivity, fun i =>
    ⟨fun q d hq hqd hd => ?_, fun d hd hd' σ => ?_⟩⟩
  · have hs := magnetization_step hν hq hqd hd
    have hb : prediction (raw (.inl i)) q ≤
        (A + Real.sqrt ((N : ℝ) ^ 3)) * Real.sqrt (boxSum ν q / (q : ℝ) ^ 3) := by
      rw [add_mul]
      rcases le_total N q with hNq | hqN
      · exact (hN q hNq i).trans (le_add_of_nonneg_right (by positivity))
      · exact (prediction_le_sup (raw_bounded _) (h₁ i) q).trans
          ((one_le_magnetization hν hq hqN).trans (le_add_of_nonneg_left (by positivity)))
    refine hb.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hH.le) (Real.sqrt_nonneg _)
    exact le_add_of_nonneg_right zero_le_one
  · refine (h₁ i σ).trans ((one_le_magnetization hν hd hd').trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact le_mul_of_one_le_left hH.le (le_add_of_nonneg_left (by positivity))

private theorem bond_raw (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist) :
    ∃ A : ℝ, 0 < A ∧ ∀ i : Fin 3, (∀ q d : ℕ, 1 ≤ q → q ≤ d → d ≤ 80 * q →
      prediction (raw (.inr i)) q ≤ A * rate ν (.inr i) d) ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ 80 → ∀ σ, |raw (.inr i) σ| ≤ A * rate ν (.inr i) d := by
  obtain ⟨B, hB, hb⟩ := boundedPrediction hν ht
  choose D hD using fun i : Fin 3 => (atom_local i).bounded.2
  let E := ∑ i, |D i|
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(B + E) * 6400, by positivity, fun i =>
    ⟨fun q d hq hqd hd => ?_, fun d hd hd' σ => ?_⟩⟩
  · have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hd₀ : (0 : ℝ) < d := by exact_mod_cast hq.trans hqd
    have hs : (d : ℝ) ^ 2 ≤ 6400 * (q : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ hd₀.le (show (d : ℝ) ≤ 80 * q by exact_mod_cast hd) 2
      linarith only [this]
    have hp := hb q q le_rfl i
    have hn := prediction_nonneg (atom i) q
    rw [rate, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    change prediction (atom i) q * _ ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hs hn, hp, hE]
  · have hd₀ : (0 : ℝ) < d := by exact_mod_cast hd
    have hs : (d : ℝ) ^ 2 ≤ 6400 := by
      have := pow_le_pow_left₀ hd₀.le (show (d : ℝ) ≤ 80 by exact_mod_cast hd') 2
      linarith only [this]
    have hσ : |atom i σ| ≤ E := (hD i σ).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    rw [rate, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    change |atom i σ| * _ ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hs (abs_nonneg (atom i σ)), hσ, hB]

/-- One constant per label, for every pattern and all lattice distances. -/
theorem lattice_bound (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (b : Fin m → Base) (p : Fin m → Site) (d : Fin m → ℕ),
      (∀ i, 1 ≤ d i) → (∀ i j, i ≠ j → d i = 1 ∨ (d i : ℝ) ≤ dist (p i) (p j)) →
      |Transfer.productWord ν (fun i => raw (b i)) p| ≤ C ^ m * ∏ i, rate ν (b i) (d i) := by
  obtain ⟨C, hC, hc⟩ := isolated_bound hν ht
  obtain ⟨A₁, h₁, ha₁⟩ := spin_raw hν ht
  obtain ⟨A₂, h₂, ha₂⟩ := bond_raw hν ht
  let A := max A₁ A₂
  have hA : 0 < A := lt_max_of_lt_left h₁
  have hpred (b : Base) (q d : ℕ) (hq : 1 ≤ q) (hqd : q ≤ d) (hd : d ≤ 80 * q) :
      prediction (raw b) q ≤ A * rate ν b d := by
    cases b with
    | inl i =>
      exact ((ha₁ i).1 q d hq hqd hd).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (rate_nonneg ν _ d))
    | inr i =>
      exact ((ha₂ i).1 q d hq hqd hd).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (rate_nonneg ν _ d))
  have hsup (b : Base) (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 80) (σ : SpinConfiguration 2) :
      |raw b σ| ≤ A * rate ν b d := by
    cases b with
    | inl i =>
      exact ((ha₁ i).2 d hd hd' σ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (rate_nonneg ν _ d))
    | inr i =>
      exact ((ha₂ i).2 d hd hd' σ).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (rate_nonneg ν _ d))
  refine ⟨C * A, by positivity, fun {m} b p d hd hs => ?_⟩
  let s := Finset.univ.filter fun i => 80 ≤ d i
  let q := fun i => if i ∈ s then d i / 40 else 1
  have hmem {i} : i ∈ s ↔ 80 ≤ d i := by simp [s]
  have hq {i} (hi : i ∈ s) : q i = d i / 40 := by simp only [q, hi, ite_true]
  have hq' {i} (hi : i ∉ s) : q i = 1 := by simp only [q, hi, ite_false]
  have hfar {i j} (hi : i ∈ s) (hij : i ≠ j) : (d i : ℝ) ≤ dist (p i) (p j) :=
    (hs i j hij).resolve_left (by have := hmem.mp hi; omega)
  have hiso : Isolated p q s := by
    intro i hi
    have hi' := hmem.mp hi
    refine ⟨by rw [hq hi]; omega, fun j hij => ?_⟩
    have h₁ : (40 : ℝ) * q i ≤ d i := by rw [hq hi]; exact_mod_cast Nat.mul_div_le (d i) 40
    have h₂ : (80 : ℝ) ≤ d i := by exact_mod_cast hi'
    have h₃ := hfar hi hij
    by_cases hj : j ∈ s
    · have h₄ : (40 : ℝ) * q j ≤ d j := by rw [hq hj]; exact_mod_cast Nat.mul_div_le (d j) 40
      have h₅ := hfar hj hij.symm
      rw [dist_comm] at h₅
      linarith only [h₁, h₂, h₃, h₄, h₅]
    rw [hq' hj]
    push_cast
    linarith only [h₁, h₂, h₃]
  have hw := hc (q := q) (E := fun i => A * rate ν (b i) (d i)) hiso (fun i => raw_bounded (b i))
    (fun i => (raw_support (b i)).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by
      by_cases hi : i ∈ s
      · have := hmem.mp hi
        rw [hq hi]
        omega
      · rw [hq' hi]))))
    (fun i => mul_nonneg hA.le (rate_nonneg ν _ _))
    (fun i hi => by
      have := hmem.mp hi
      rw [hq hi]
      exact hpred _ _ _ (by omega) (by omega) (by omega))
    (fun i hi σ => hsup _ _ (hd i) (lt_of_not_ge fun h => hi (hmem.mpr h)).le σ)
  refine hw.trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
    mul_assoc]

/-- The inverse fourth power bounds two equally oriented bonds in every
relative position. -/
theorem bondPair_bound (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 3) (x : Site) (d : ℕ), (d : ℝ) ≤ ‖x‖ →
      (d : ℝ) ^ 4 * |bondPair ν betaChi i x| ≤ C := by
  obtain ⟨C, hC, hc⟩ := lattice_bound hν ht
  refine ⟨C ^ 2, by positivity, fun i x d hd => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hp
  · simpa using sq_nonneg C
  have hp' : (0 : ℝ) < d := by exact_mod_cast hp
  have hb := hc (fun _ : Fin 2 => .inr i) ![0, x] (fun _ => d) (fun _ => hp) (by
    intro j k hjk
    refine .inr (hd.trans_eq ?_)
    fin_cases j <;> fin_cases k <;> simp_all [dist_eq_norm])
  have he : Transfer.productWord ν (fun _ : Fin 2 => raw (.inr i)) ![0, x] =
      bondPair ν betaChi i x := by
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [Fin.prod_univ_two, raw, ← atom_shift]
    rfl
  rw [he] at hb
  simp only [rate, Fin.prod_const] at hb
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  field_simp

/-- The longitudinal two-current measurement stays bounded. -/
theorem axialCoefficient_bound (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 3) (n : ℕ), |axialCoefficient ν i n| ≤ C := by
  obtain ⟨C, hC, hc⟩ := bondPair_bound hν ht
  refine ⟨C, hC, fun i n => ?_⟩
  rw [axialCoefficient, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  exact hc i _ n (by rw [Pi.norm_single]; simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound
end
