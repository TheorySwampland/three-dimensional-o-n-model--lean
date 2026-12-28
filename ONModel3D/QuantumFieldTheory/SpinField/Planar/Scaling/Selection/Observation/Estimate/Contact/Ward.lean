module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Away
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Insertion

/-! Only positions outside the contact core are used in the reference
Ward estimate. The scalar multiplying the two-point function is
retained exactly when the same fraction of the two legs is removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact

open Critical NonGaussian MeasureTheory
open Observation.Lattice (term)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : Spacing} {m : ℕ} {p : RealTest}
    {q D d E B : ℝ}

theorem centered (hν : IsFreeBoundaryState betaChi ν) (hm : 0 < m)
    (l : Fin 2 → Fin 2) (Y : (Fin 2 → Site) → ℝ) (hD : 0 ≤ D)
    (h : ∀ x, weight ν a (fun _ => p) x ≠ 0 → (m : ℝ) < dist (x 1) (x 0) →
      |Y x - d * spinMoment ν (fun _ => 0) x| ≤ D * spinMoment ν l x) :
    |away ν a p m Y - d * away ν a p m (spinMoment ν (fun _ => 0))| ≤
      D * ∑' x, |term ν a l (fun _ => p) x| := by
  let w := weight ν a (fun _ : Fin 2 => p)
  let G : (Fin 2 → Site) → ℝ := spinMoment ν (fun _ => 0)
  let Z x := retained m x * (Y x - d * G x)
  have hz (x) (hx : w x ≠ 0) :
      |Z x - 0 * spinMoment ν (fun _ => 0) x| ≤ D * spinMoment ν l x := by
    rw [zero_mul, sub_zero]
    by_cases hr : retained m x = 0
    · simp only [Z, hr, zero_mul, abs_zero]
      exact mul_nonneg hD ((Mesh.input_of_free hν).positive 2 l x)
    simp only [Z, abs_mul, abs_of_nonneg (retained_nonneg _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (retained_le m x)).trans
      (h x hx (separated hm hr))
  have hc := centered_sum hν a (fun _ => 0) l (fun _ => p) Z (D := D) (d := 0) hz
  have hg : Summable (fun x => w x * G x) := summable_term (fun _ => 0) (fun _ => p) ν a
  have hs : Summable (fun x => retained m x * (w x * G x)) := by
    simpa only [retained, sub_mul, one_mul] using hg.sub (summable_cut hg m)
  have he : away ν a p m Y = (∑' x, w x * Z x) + d * away ν a p m G := by
    unfold away
    rw [← tsum_mul_left, ← hc.1.tsum_add (hs.mul_left d)]
    apply tsum_congr
    intro x
    change retained m x * (w x * Y x) = w x * Z x + d * (retained m x * (w x * G x))
    unfold Z
    ring
  rw [he, add_sub_cancel_right]
  simpa only [zero_mul, sub_zero] using hc.2

/-- A two-leg estimate with no hypothesis on the contact core. -/
def PairWard (T : Insertion a) (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : RealTest)
    (m : ℕ) (q D E : ℝ) : Prop :=
  ∃ (l : Fin 2 → Fin 2) (W : Insertion.Mask 2),
    |away ν a p m (velocity ν (fun _ => 0)) -
      away ν a p m (fun x => T.total (T.reading ν (fun _ => 0) W x))| ≤ E ∧
    ∀ x, weight ν a (fun _ => p) x ≠ 0 → (m : ℝ) < dist (x 1) (x 0) →
      ∀ j k, k ∈ T.levels → ∀ z ∈ (T.shell k).offsets,
        |(T.shell k).r ^ 3 * (T.shell k).length * T.reading ν (fun _ => 0) W x j k z -
          (T.shell k).b z * spinMoment ν (fun _ => 0) x| ≤ D * spinMoment ν l x * q ^ k

theorem PairWard.bound {T : Insertion a} (h : PairWard T ν p m q D E)
    (hν : IsFreeBoundaryState betaChi ν) (hm : 0 < m)
    (h₀ : 0 ≤ q) (h₁ : q < 1) (hD : 0 ≤ D)
    (hb : ∀ l : Fin 2 → Fin 2, ∑' x, |term ν a l (fun _ => p) x| ≤ B) :
    |away ν a p m (velocity ν (fun _ => 0)) -
      2 * T.common * away ν a p m (spinMoment ν (fun _ => 0))| ≤
        E + 2 * 27 * (1 - q)⁻¹ * D * B := by
  obtain ⟨l, W, he, h⟩ := h
  have hq := sub_pos.mpr h₁
  let Y x := T.total (T.reading ν (fun _ => 0) W x)
  refine (abs_sub_le _ (away ν a p m Y) _).trans (add_le_add he ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb l)
    (by positivity : 0 ≤ 2 * 27 * (1 - q)⁻¹ * D))
  refine centered hν hm l Y (by positivity) ?_
  intro x hx hdist
  have hs := T.total_bound (T.reading ν (fun _ => 0) W x) h₀ h₁
    (mul_nonneg hD ((Mesh.input_of_free hν).positive 2 l x)) (h x hx hdist)
  rw [Nat.cast_ofNat, ← mul_assoc _ D] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact
end
