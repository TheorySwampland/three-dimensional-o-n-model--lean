module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Combination

/-!
# Constant normalization at contact

Each mesh has an exact two-term decomposition of the smeared stress.
The original limits force the same decomposition of the insertion, even
at overlapping windows. The two changes of scale tend to one independently.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {Δ B : ℝ} {z : Spacing → Spacing} {D : Calibration} {l : Part → ℝ}
    {T : Insertion} {a : ℕ → Spacing} {n : ℕ} {f : Fin n → SpinTest 2}
    {A : Point 2 → Tensor}

/-- Exact decomposition at one spacing, before taking the limit. -/
theorem smeared_split (hS : IsRawField S) (b : Spacing) (k : ℕ) (W : Part → Width)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    smeared ν S Δ B z D b k W f A =
      smeared ν S Δ B z D b k W f (fun y => component (A y) .diagonal) +
      smeared ν S Δ B z D b k W f (fun y => component (A y) .shear) := by
  simpa only [one_mul] using
    smeared_combination (ν := ν) (D := D) (D' := D) (Δ := Δ) (B := B) (z := z)
      (a := b) (k := k) (k' := k) (W := W) (W' := W) (A := A) (u := 1) (v := 1)
      hS hf (isWindow_component hA .diagonal).1 (isWindow_component hA .shear).1
      (fun y => by simpa only [one_smul] using readTensor_split D Δ B z b k (A y) W)

/-- The two ratios can be taken outside the expectation and the site sum.
The two components may use unrelated schedules. -/
theorem smeared_constantNormalization (hS : IsRawField S)
    (hD : ∀ c m, 0 < D.factor c m) (b : Spacing) (k : ℕ) (W : Part → Width)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    smeared ν S Δ B z (constantNormalization D l) b k W f A =
      partRatio D l b k .diagonal (W .diagonal) *
        smeared ν S Δ B z D b k W f (fun y => component (A y) .diagonal) +
      partRatio D l b k .shear (W .shear) *
        smeared ν S Δ B z D b k W f (fun y => component (A y) .shear) :=
  smeared_combination hS hf (isWindow_component hA .diagonal).1
    (isWindow_component hA .shear).1
    (fun y => readTensor_change hD Δ B z b k (A y) W)

/-- The common insertion inherits the cubic decomposition from the fixed
width readings by uniqueness of limits. -/
theorem contact_split_of_reference (hS : IsRawField S)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (h : ∀ H, IsWindow H → Tendsto
      (fun k => smeared ν S Δ B z D (a k) k (fun _ => .reference) f H) atTop (𝓝 (T n f H))) :
    T n f A = T n f (fun y => component (A y) .diagonal) +
      T n f (fun y => component (A y) .shear) := by
  have hpart (c : Part) := h _ (isWindow_component hA c)
  exact tendsto_nhds_unique (h A hA) (((hpart .diagonal).add (hpart .shear)).congr
    (fun k => (smeared_split hS (a k) k (fun _ => .reference) hf hA).symm))

/-- Replacing the measured factors by their positive limits preserves the
single-stress limit on all compact tests, including contacts. -/
theorem contact_constantNormalization (hS : IsRawField S)
    (hD : ∀ c m, 0 < D.factor c m) (hp : ∀ c, 0 < l c)
    (hw : ∀ c, Tendsto (D.factor c) atTop (𝓝 (l c)))
    (ha : Vanishing a) (hc : Contact ν S Δ B z D T a) :
    Contact ν S Δ B z (constantNormalization D l) T a := by
  intro W hW n f hf A hA
  have hW' (c : Part) : Fits D a (W c) := fits_constantNormalization.mp (hW c)
  have hpart (c : Part) := (tendsto_partRatio hp hw ha c (hW' c)).mul
    (hc W hW' n f hf _ (isWindow_component hA c))
  have ht := (hpart .diagonal).add (hpart .shear)
  rw [one_mul, one_mul] at ht
  rw [contact_split_of_reference hS hf hA (hc (fun _ => .reference) (fun _ => trivial) n f hf)]
  exact ht.congr (fun k => (smeared_constantNormalization hS hD (a k) k W hf hA).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
