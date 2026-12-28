module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Mass

/-! Integrated insertions in the original state. Each shell carries a
single real component of a local observable, evaluated at an integer
offset. The anchor can be the marked site for a small shell, or the
origin for a distant one. The insertion is shared by both magnetic words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate

open Critical NonGaussian MeasureTheory
open Observation.Lattice (term value)

structure Insertion (a : Spacing) extends Family a where
  anchor : ℕ → Site → Site
  field : ℕ → Site → SpinConfiguration 2 → ℝ

namespace Insertion

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : Spacing} {n : ℕ} (T : Insertion a)
    {l : Fin n → Fin 2} {f : Fin n → RealTest} {q D E B : ℝ}

abbrev Mask (n : ℕ) := (Fin n → Site) → Fin n → ℕ → Site → ℝ

def reading (ν : ProbabilityMeasure (SpinConfiguration 2)) (l : Fin n → Fin 2)
    (W : Mask n) (x : Fin n → Site) (j : Fin n) (k : ℕ) (z : Site) : ℝ :=
  W x j k z * ∫ σ, T.field k (T.anchor k (x j) + z) σ *
    ∏ i, (σ (x i)).val (l i) ∂ν.toMeasure

def paired (ν : ProbabilityMeasure (SpinConfiguration 2)) (l : Fin n → Fin 2)
    (f : Fin n → RealTest) (W : Mask n) : ℝ :=
  ∑' x, weight ν a f x * T.total (T.reading ν l W x)

/-- The Ward comparison is made before reference subtraction. The local
estimate uses one coefficient per relative offset for all legs. The
auxiliary component word m only controls the absolute error. -/
def Ward (ν : ProbabilityMeasure (SpinConfiguration 2)) (l : Fin n → Fin 2)
    (f : Fin n → RealTest) (q D E : ℝ) : Prop :=
  ∃ (m : Fin n → Fin 2) (W : Mask n),
    |transported ν a l f - T.paired ν l f W| ≤ E ∧
    ∀ x, weight ν a f x ≠ 0 → ∀ j k, k ∈ T.levels → ∀ z ∈ (T.shell k).offsets,
      |(T.shell k).r ^ 3 * (T.shell k).length * T.reading ν l W x j k z -
        (T.shell k).b z * spinMoment ν l x| ≤ D * spinMoment ν m x * q ^ k

theorem paired_bound (hν : IsFreeBoundaryState betaChi ν) (m : Fin n → Fin 2) (W : Mask n)
    (h₀ : 0 ≤ q) (h₁ : q < 1) (hD : 0 ≤ D)
    (h : ∀ x, weight ν a f x ≠ 0 → ∀ j k, k ∈ T.levels → ∀ z ∈ (T.shell k).offsets,
      |(T.shell k).r ^ 3 * (T.shell k).length * T.reading ν l W x j k z -
        (T.shell k).b z * spinMoment ν l x| ≤ D * spinMoment ν m x * q ^ k) :
    Summable (fun x => weight ν a f x * T.total (T.reading ν l W x)) ∧
    |T.paired ν l f W - n * T.common * value ν a l f| ≤
      n * 27 * (1 - q)⁻¹ * D * ∑' x, |term ν a m f x| := by
  apply centered_sum hν a l m f (fun x => T.total (T.reading ν l W x))
  intro x hx
  have hp := (Mesh.input_of_free hν).positive n m x
  rw [mul_assoc _ D]
  exact T.total_bound _ h₀ h₁ (mul_nonneg hD hp) (h x hx)

theorem ward_bound (hν : IsFreeBoundaryState betaChi ν)
    (h₀ : 0 ≤ q) (h₁ : q < 1) (hD : 0 ≤ D)
    (hb : ∀ m : Fin n → Fin 2, ∑' x, |term ν a m f x| ≤ B) (h : T.Ward ν l f q D E) :
    |transported ν a l f - n * T.common * value ν a l f| ≤ E + n * 27 * (1 - q)⁻¹ * D * B := by
  obtain ⟨m, W, he, hs⟩ := h
  have ha := T.paired_bound hν m W h₀ h₁ hD hs
  have hq := sub_pos.mpr h₁
  exact (abs_sub_le _ (T.paired ν l f W) _).trans (add_le_add he
    (ha.2.trans (mul_le_mul_of_nonneg_left (hb m) (by positivity))))

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate
end
