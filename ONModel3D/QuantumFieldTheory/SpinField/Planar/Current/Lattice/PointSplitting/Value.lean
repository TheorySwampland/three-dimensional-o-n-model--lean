module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Physical

/-!
# Replacing one pair by the current along its direction

At a radius much larger than the length, the pair and the contracted
bonds have the same prediction up to an error which is small against
the inverse square. In physical units the error of a slot tends to zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Screen.Flow (atom atom_local BoundedPrediction Predictions prediction_sum)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {p : ℕ → ℕ} {ρ B : ℝ}

/-- The single-slot statement for a sequence of growing pairs. No rate
and no convergence of the directions is asked for. -/
def Replaces (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ (ξ : ℕ → Site) (p : ℕ → ℕ),
    Tendsto (fun k => radius (displacement (ξ k))) atTop atTop →
    Tendsto (fun k => radius (displacement (ξ k)) / (p k : ℝ)) atTop (𝓝 0) →
    Tendsto (fun k => (p k : ℝ) ^ 2 *
      prediction (pair ν (ξ k) 0 - directed (direction (ξ k))) (p k)) atTop (𝓝 0)

/-- The reading of a probe before the change to physical units. -/
def base (ν : ProbabilityMeasure (SpinConfiguration 2)) (k : ℕ) : Probe → Observable
  | .bond i => atom i
  | .pair ξ => pair ν (ξ k) 0

theorem origin_probe (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (k : ℕ) (c : Probe) :
    origin ν z b k (.inr c) = (b.val⁻¹ ^ 2) • base ν k c := by
  cases c <;> rfl

theorem base_bounded (ν : ProbabilityMeasure (SpinConfiguration 2)) (k : ℕ) (c : Probe) :
    IsBoundedObservable (base ν k c) := by
  cases c with
  | bond i => exact (atom_local i).bounded
  | pair ξ => exact pair_bounded ν (ξ k)

theorem prediction_zero (n : ℕ) : prediction 0 n = 0 := by
  simpa using prediction_smul 0 (0 : Observable) n

theorem directed_prediction (hb : ∀ R, Predictions R B) (v : Point 2) (n : ℕ) :
    (n : ℝ) ^ 2 * prediction (directed v) n ≤ (∑ i, |v i|) * B := by
  refine (mul_le_mul_of_nonneg_left (prediction_sum (T := Finset.univ)
    (F := fun i => v i • atom i) (fun i _ => (atom_local i).bounded.smul _) n)
    (sq_nonneg _)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [prediction_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb n n le_rfl i) (abs_nonneg _)

/-- A slot in physical units is small once its squared radius times its
prediction is small. -/
theorem physical_zero (hρ : 0 < ρ)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) {X : ℕ → Observable}
    (hX : Tendsto (fun k => (p k : ℝ) ^ 2 * prediction (X k) (p k)) atTop (𝓝 0)) :
    Tendsto (fun k => prediction (((a k).val⁻¹ ^ 2) • X k) (p k)) atTop (𝓝 0) := by
  have h := hX.div (hp.pow 2) (pow_ne_zero 2 hρ.ne')
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [hp.eventually_const_lt hρ] with k hk
  have hq : (p k : ℝ) ≠ 0 := fun h => by simp [h] at hk
  have ha := (a k).property.ne'
  rw [prediction_smul, abs_of_nonneg (by positivity)]
  change (p k : ℝ) ^ 2 * prediction (X k) (p k) / ((a k).val * (p k : ℝ)) ^ 2 = _
  field_simp

theorem base_error (hr : Replaces ν) (hρ : 0 < ρ)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) {c : Probe} (hc : c.Fits a) :
    Tendsto (fun k => (p k : ℝ) ^ 2 *
      prediction (base ν k c - directed (c.polarization k)) (p k)) atTop (𝓝 0) := by
  cases c with
  | bond i =>
    simp only [base, polarization_bond, directed_axis, sub_self, prediction_zero, mul_zero]
    exact tendsto_const_nhds
  | pair ξ =>
    refine hr ξ p hc.1 ?_
    have h := hc.2.div hp hρ.ne'
    rw [zero_div] at h
    exact h.congr fun k => mul_div_mul_left _ _ (a k).property.ne'

/-- The polarization can be replaced by its limit at the same cost. -/
theorem slot_error (hr : Replaces ν) (hB : BoundedPrediction) (hρ : 0 < ρ)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) {c : Probe} (hc : c.Fits a)
    {v : Point 2} (hv : Tendsto (fun k => c.polarization k) atTop (𝓝 v)) :
    Tendsto (fun k => prediction (origin ν z (a k) k (.inr c) -
      ((a k).val⁻¹ ^ 2) • directed v) (p k)) atTop (𝓝 0) := by
  obtain ⟨B, _, hb⟩ := hB
  simp only [origin_probe, ← smul_sub]
  refine physical_zero hρ hp ?_
  have hd : Tendsto (fun k => (∑ i, |(c.polarization k - v) i|) * B) atTop (𝓝 0) := by
    have h : Tendsto (fun k => ∑ i, |(c.polarization k - v) i|) atTop
        (𝓝 (∑ i : Fin 3, |(v - v) i|)) :=
      tendsto_finsetSum _ fun i _ => (((tendsto_pi_nhds.mp hv) i).sub_const (v i)).abs
    simpa using h.mul_const B
  have hs := (base_error hr hρ hp hc).add hd
  rw [add_zero] at hs
  refine squeeze_zero (fun k => mul_nonneg (sq_nonneg _) (prediction_nonneg _ _))
    (fun k => ?_) hs
  have he : base ν k c - directed v =
      (base ν k c - directed (c.polarization k)) + directed (c.polarization k - v) := by
    rw [directed_sub]
    abel
  rw [he]
  calc
    _ ≤ (p k : ℝ) ^ 2 * (prediction (base ν k c - directed (c.polarization k)) (p k) +
        prediction (directed (c.polarization k - v)) (p k)) :=
      mul_le_mul_of_nonneg_left (prediction_add_le ((base_bounded ν k c).sub
        (directed_bounded _)) (directed_bounded _) _) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add le_rfl (directed_prediction hb _ _)

theorem physical_bound (hρ : 0 < ρ)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) {X : ℕ → Observable} {E : ℝ}
    (hX : ∀ᶠ k in atTop, (p k : ℝ) ^ 2 * prediction (X k) (p k) ≤ E) :
    ∀ᶠ k in atTop, prediction (((a k).val⁻¹ ^ 2) • X k) (p k) ≤ E / (ρ / 2) ^ 2 := by
  filter_upwards [hX, hp.eventually_const_le (half_lt_self hρ)] with k hk hk'
  have ha := (a k).property
  rw [prediction_smul, abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((a k).val⁻¹ ^ 2 * prediction (X k) (p k)) * ((a k).val * p k) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk' 2)
        (mul_nonneg (by positivity) (prediction_nonneg _ _))
    _ = (p k : ℝ) ^ 2 * prediction (X k) (p k) := by
      have h₀ : (a k).val ≠ 0 := ne_of_gt ha
      field_simp
    _ ≤ E := hk

theorem directed_eventually_bounded (hB : BoundedPrediction) (hρ : 0 < ρ)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) (v : Point 2) :
    ∃ E : ℝ, ∀ᶠ k in atTop, prediction (((a k).val⁻¹ ^ 2) • directed v) (p k) ≤ E := by
  obtain ⟨B, _, hb⟩ := hB
  exact ⟨_, physical_bound hρ hp (.of_forall fun k => directed_prediction hb v (p k))⟩

theorem polarization_le (k : ℕ) (c : Probe) (i : Fin 3) : |c.polarization k i| ≤ 1 := by
  have h := coordinate_le (c.offset k) i
  have hr : 0 ≤ radius (displacement (c.offset k)) := Real.sqrt_nonneg _
  change |(radius (displacement (c.offset k)))⁻¹ * _| ≤ 1
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hr)]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr)).trans inv_mul_le_one

/-- Every fitting probe has a bounded prediction in physical units. -/
theorem probe_bounded (hr : Replaces ν) (hB : BoundedPrediction) (z : Spacing → Spacing)
    (hρ : 0 < ρ) (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) {c : Probe}
    (hc : c.Fits a) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ k in atTop, prediction (origin ν z (a k) k (.inr c)) (p k) ≤ E := by
  obtain ⟨B, hB, hb⟩ := hB
  refine ⟨(1 + 3 * B) / (ρ / 2) ^ 2, by positivity, ?_⟩
  simp only [origin_probe]
  refine physical_bound hρ hp ?_
  filter_upwards [(base_error hr hρ hp hc).eventually_le_const one_pos] with k hk
  have he : base ν k c =
      (base ν k c - directed (c.polarization k)) + directed (c.polarization k) := by abel
  have hs : (∑ i, |c.polarization k i|) ≤ 3 :=
    (Finset.sum_le_sum fun i _ => polarization_le k c i).trans_eq (by simp)
  rw [he]
  refine (mul_le_mul_of_nonneg_left (prediction_add_le ((base_bounded ν k c).sub
    (directed_bounded _)) (directed_bounded _) _) (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add hk ((directed_prediction hb _ _).trans
    (mul_le_mul_of_nonneg_right hs hB.le))

/-- A radius, in lattice units, of a box containing the slot. -/
def wide (k : ℕ) : Slot → ℕ
  | .inl _ => 0
  | .inr (.bond _) => 1
  | .inr (.pair ξ) => reach (ξ k)

theorem origin_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (k : ℕ) (l : Slot) :
    DependsOn (origin ν z b k l) (box (wide k l) : Set Site) := by
  intro σ τ h
  match l with
  | .inl i => simp only [origin, Pi.smul_apply, h 0 (zero_mem_box _)]
  | .inr (.bond i) =>
    have hs := (atom_local i).depends h
    simp only [origin_probe, base, Pi.smul_apply, hs]
  | .inr (.pair ξ) =>
    have hs := pair_local ν (ξ k) h
    simp only [origin_probe, base, Pi.smul_apply, hs]

/-- A fitting slot has vanishing physical size. -/
theorem wide_zero (ha : Vanishing a) {l : Slot} (hl : ∀ c, l = .inr c → c.Fits a) :
    Tendsto (fun k => (a k).val * (wide k l : ℝ)) atTop (𝓝 0) := by
  match l with
  | .inl i => simpa only [wide, Nat.cast_zero, mul_zero] using tendsto_const_nhds
  | .inr (.bond i) =>
    have h : Tendsto (fun k => (a k).val) atTop (𝓝 0) := ha
    simpa only [wide, Nat.cast_one, mul_one] using h
  | .inr (.pair ξ) =>
    have h := (hl _ rfl).2.add ha
    rw [add_zero] at h
    refine squeeze_zero (fun k => mul_nonneg (a k).property.le (Nat.cast_nonneg _))
      (fun k => ?_) h
    calc
      _ ≤ (a k).val * (radius (displacement (ξ k)) + 1) :=
        mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le (a k).property.le
      _ = _ := by rw [mul_add, mul_one]

theorem origin_supported (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (ha : Vanishing a) (hρ : 0 < ρ)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) {l : Slot}
    (hl : ∀ c, l = .inr c → c.Fits a) :
    ∀ᶠ k in atTop, DependsOn (origin ν z (a k) k l) (box (p k) : Set Site) := by
  filter_upwards [(wide_zero ha hl).eventually_lt hp hρ] with k hk
  have h := lt_of_mul_lt_mul_left hk (a k).property.le
  exact (origin_local ν z (a k) k l).mono
    (Finset.coe_subset.mpr (Cut.box_subset (Nat.cast_le.mp h.le)))

theorem origin_bounded (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (k : ℕ) (l : Slot) : IsBoundedObservable (origin ν z b k l) := by
  cases l with
  | inl i => exact (coordinate_bounded 0 i).smul _
  | inr c =>
    rw [origin_probe]
    exact (base_bounded ν k c).smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
