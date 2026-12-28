module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Radius

/-!
# Products of currents and spins at arbitrary nearest distances

Each label pays a power of its own nearest distance, cut off at the
lattice spacing. The labels may collide in any pattern.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ γ : ℝ}

theorem spin_point (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hγ : Δ < γ) (hγ' : γ < 3 / 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ a : Spacing in atBot, ∀ i : Fin 2,
      (∀ q : ℕ, 1 ≤ q → a.val * q ≤ 1 →
        prediction (base z a (.inl i)) q ≤ A * (a.val * q) ^ (-γ)) ∧
      ∀ σ, |base z a (.inl i) σ| ≤ A * a.val ^ (-γ) := by
  have hγ₀ : 0 ≤ γ := by linarith only [h.lower, hγ]
  obtain ⟨L, hL, hl⟩ := magnetic_unit hν hS h hγ hγ'
  obtain ⟨A, hA, ha⟩ := oneArmPrediction hν ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  have hNγ : 0 ≤ (N : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨L * (A + N ^ γ + 1), by positivity, ?_⟩
  filter_upwards [hl, eventually_le_atBot (⟨1, one_pos⟩ : Spacing)] with a ha' ha₁ i
  have ha₀ : 0 < a.val := a.property
  have hz₀ : 0 < (z a).val := (z a).property
  have hz : (z a).val ≤ L * a.val ^ (-γ) := by
    have hb := ha' 1 le_rfl (by simpa using (show a.val ≤ 1 from ha₁))
    simp only [Nat.cast_one, one_pow, div_one, mul_one] at hb
    refine (le_mul_of_one_le_right hz₀.le (Real.one_le_sqrt.mpr ?_)).trans hb
    calc
      (1 : ℝ) = twoPoint ν 0 := (StatisticalMechanics.PhaseDiagram.spinTwoPoint_zero ν).symm
      _ ≤ boxSum ν 1 := Finset.single_le_sum (f := twoPoint ν)
        (fun y _ => Threshold.twoPoint_nonneg hν y) (mem_box_norm.mpr (by simp))
  have hsup (σ : SpinConfiguration 2) : |base z a (.inl i) σ| ≤ L * a.val ^ (-γ) := by
    have h₁ : |(σ 0).val i| ≤ 1 := (Real.norm_eq_abs _).symm.trans_le
      ((PiLp.norm_apply_le (σ 0).val i).trans_eq (norm_eq_of_mem_sphere _))
    rw [base, abs_mul, abs_of_pos hz₀]
    exact (mul_le_of_le_one_right hz₀.le h₁).trans hz
  refine ⟨fun q hq hu => ?_, fun σ => (hsup σ).trans ?_⟩
  · have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
    have hpow : 0 ≤ (a.val * q) ^ (-γ) := Real.rpow_nonneg (by positivity) _
    rcases le_total N q with hNq | hqN
    · change prediction ((z a).val • (fun σ => (σ 0).val i : Observable)) q ≤ _
      rw [prediction_smul, abs_of_pos hz₀]
      refine (mul_le_mul_of_nonneg_left (hN q hNq i) hz₀.le).trans ?_
      rw [mul_left_comm]
      refine (mul_le_mul_of_nonneg_left (ha' q hq hu) hA.le).trans ?_
      nlinarith only [mul_nonneg (mul_nonneg hL.le hpow) (add_nonneg hNγ zero_le_one)]
    refine (prediction_le_sup (base_bounded z a _) hsup q).trans ?_
    have he : a.val ^ (-γ) = (q : ℝ) ^ γ * (a.val * q) ^ (-γ) := by
      rw [Real.mul_rpow ha₀.le hq₀.le, mul_left_comm, ← Real.rpow_add hq₀, add_neg_cancel,
        Real.rpow_zero, mul_one]
    have hle : (q : ℝ) ^ γ ≤ (N : ℝ) ^ γ :=
      Real.rpow_le_rpow hq₀.le (Nat.cast_le.mpr hqN) hγ₀
    rw [he]
    have h₂ := mul_le_mul_of_nonneg_right hle hpow
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hL.le, mul_nonneg (mul_nonneg hL.le hpow) hA.le,
      mul_nonneg hL.le hpow]
  · have hpow : 0 ≤ a.val ^ (-γ) := Real.rpow_nonneg ha₀.le _
    nlinarith only [mul_nonneg (mul_nonneg hL.le hpow) (add_nonneg hA.le hNγ)]

/-- One amplitude serves all five basic insertions. -/
theorem base_point (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hp : BoundedPrediction)
    (hγ : Δ < γ) (hγ' : γ < 3 / 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ a : Spacing in atBot, ∀ b : Base,
      (∀ q : ℕ, 1 ≤ q → a.val * q ≤ 1 →
        prediction (base z a b) q ≤ A * (a.val * q) ^ (-power γ b)) ∧
      ∀ σ, |base z a b σ| ≤ A * a.val ^ (-power γ b) := by
  obtain ⟨A, hA, ha⟩ := spin_point hν hS h ht hγ hγ'
  obtain ⟨B, hB, hb⟩ := bond_point hp
  refine ⟨max A B, lt_max_of_lt_left hA, ?_⟩
  filter_upwards [ha] with a ha' b
  have ha₀ : 0 < a.val := a.property
  cases b with
  | inl i =>
    exact ⟨fun q hq hu => ((ha' i).1 q hq hu).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)),
      fun σ => ((ha' i).2 σ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha₀.le _))⟩
  | inr i =>
    exact ⟨fun q hq _ => ((hb a z i).1 q hq).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)),
      fun σ => ((hb a z i).2 σ).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ha₀.le _))⟩

/-- The constant depends only on the number of labels. -/
theorem baseWord_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hp : BoundedPrediction)
    (hγ : Δ < γ) (hγ' : γ < 3 / 2) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : Spacing in atBot, ∀ (b : Fin m → Base) (p : Fin m → Site)
      (r : Fin m → ℝ), (∀ i, 0 ≤ r i) → (∀ i, r i ≤ 1) →
      (∀ i j, i ≠ j → r i ≤ a.val * dist (p i) (p j)) →
      |baseWord ν z a b p| ≤ C * ∏ i, (a.val + r i) ^ (-power γ (b i)) := by
  have hγ₀ : 0 ≤ γ := by linarith only [h.lower, hγ]
  obtain ⟨C, hC, hc⟩ := word_bound hν ht
  obtain ⟨A, hA, ha⟩ := base_point hν hS h ht hp hγ hγ'
  refine ⟨C ^ m * (A * 160 ^ (2 : ℝ)) ^ m, by positivity, ?_⟩
  filter_upwards [ha] with a ha' b p r hr hr' hd
  have ha₀ : 0 < a.val := a.property
  have hpow (b : Base) : 0 ≤ power γ b ∧ power γ b ≤ 2 := by
    cases b with
    | inl _ => exact ⟨hγ₀, hγ'.le.trans (by norm_num)⟩
    | inr _ => exact ⟨zero_le_two, le_rfl⟩
  have hw := hc (X := fun i => base z a (b i)) (k := fun _ => 1) (α := fun i => power γ (b i))
    (A := fun _ => A) (r := r) (a := a) (x := p) (fun i => base_bounded z a (b i))
    (fun i => base_support z a (b i)) (fun i => (hpow (b i)).1) (fun _ => hA.le)
    (fun _ => le_rfl) hr hr' hd (fun i => (ha' (b i)).1) (fun i => .inr ⟨rfl, (ha' (b i)).2⟩)
  refine hw.trans ?_
  rw [mul_assoc (C ^ m)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC.le _)
  rw [Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_right ?_
    (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (add_nonneg ha₀.le (hr i)) _)
  refine (Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (hpow (b i)).2) hA.le).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound
end
