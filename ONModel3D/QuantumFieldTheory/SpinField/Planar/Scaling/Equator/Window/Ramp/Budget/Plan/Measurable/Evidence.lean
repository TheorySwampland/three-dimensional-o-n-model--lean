module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Ratio

/-!
# Information of a finite collection of magnetic windows

The information that all fresh windows give about a set of true spins is the
mean logarithm of the ratio of two likelihoods of the windows. Each likelihood
lies between fixed powers of 1 / 2 and 3 / 2, so the logarithm is bounded by a
constant which depends on the number of windows only.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open UniqueCFT.Entropy
open Budget.Trial Budget.Trial.Magnetic

variable {ν : Channel.State} {X : ℝ} {U J P : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {p : Magnetic.Sample}

/-- The likelihood of all windows between two fixed powers. -/
theorem evidence_bounds (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) (p : Magnetic.Sample) :
    (1 / 2 : ℝ) ^ A.card ≤ evidence ν X U J D A p ∧
      evidence ν X U J D A p ≤ (3 / 2 : ℝ) ^ A.card := by
  have hi : Integrable (fun σ : Channel.Field => factor A ((σ,p.1.2),p.2))
      (state ν X U J D ∅ p).toMeasure :=
    (continuous_factor A p).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [evidence_eq]
  constructor
  · simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_const _) hi fun σ => (factor_bounds A ((σ,p.1.2),p.2)).1
  · simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono hi (integrable_const _) fun σ => (factor_bounds A ((σ,p.1.2),p.2)).2

theorem log_evidence_bound (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) (p : Magnetic.Sample) :
    |Real.log (evidence ν X U J D A p)| ≤ A.card * Real.log 2 := by
  obtain ⟨h₁,h₂⟩ := evidence_bounds ν X U J D A p
  have h₀ := evidence_pos ν X U J D A p
  have h₃ : Real.log ((1 / 2 : ℝ) ^ A.card) = -(A.card * Real.log 2) := by
    rw [Real.log_pow,one_div,Real.log_inv,mul_neg]
  have h₄ : evidence ν X U J D A p ≤ (2 : ℝ) ^ A.card :=
    h₂.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  refine abs_le.mpr ⟨h₃.symm.trans_le (Real.log_le_log (by positivity) h₁),?_⟩
  exact (Real.log_le_log h₀ h₄).trans_eq (Real.log_pow _ _)

/-- The logarithm of the ratio after and before the spins P are revealed. -/
def gain (ν : Channel.State) (X : ℝ) (U J P : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) (p : Magnetic.Sample) : ℝ :=
  Real.log (evidence ν X U (J ∪ P) D A p / evidence ν X U J D A p)

theorem gain_bound (ν : Channel.State) (X : ℝ) (U J P : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) (p : Magnetic.Sample) :
    |gain ν X U J P D A p| ≤ 2 * (A.card * Real.log 2) := by
  rw [gain,Real.log_div (evidence_pos ..).ne' (evidence_pos ..).ne',two_mul]
  exact (abs_sub _ _).trans (add_le_add (log_evidence_bound ..) (log_evidence_bound ..))

private theorem labels_empty (L : Finset Label) : labels L ∅ = old L := by
  simp [labels,fresh]

private theorem conditional_windows (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) (p : Magnetic.Sample) :
    conditional ν X U (old (White.labels J D)) (fresh A) p = evidence ν X U J D A p := by
  have h₁ : likelihood ν X U (old (White.labels J D) ∪ fresh A) p = density ν X U J D A p :=
    likelihood_labels ν X U J D A p
  have h₂ : likelihood ν X U (old (White.labels J D)) p = density ν X U J D ∅ p := by
    rw [← labels_empty]
    exact likelihood_labels ν X U J D ∅ p
  rw [conditional,h₁,h₂,evidence]

/-- The information of all windows as one bounded mean. -/
theorem cmi_windows (hν : ResamplesWindow betaChi U ν) (X : ℝ)
    (hp : P ⊆ U) (hj : J ⊆ U) (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) :
    cmi (Magnetic.H ν X) (old (truth P)) (old (White.labels J D)) (fresh A) =
      ∫ p, gain ν X U J P D A p ∂Magnetic.law ν X A := by
  have h₀ : ∀ j ∈ (∅ : Finset Magnetic.Tag), j.2.1 ⊆ U := fun j hj => absurd hj (notMem_empty j)
  have hi := inside_record hj hd h₀
  rw [labels_empty] at hi
  have hb : (old (truth P) ∪ old (White.labels J D) ∪ fresh A).toRight ⊆ A := by
    rw [← old_union]
    exact (labels_right _ _).le
  have ht : old (truth P) ∪ old (White.labels J D) = old (White.labels (J ∪ P) D) := by
    have h := truth_record P J D ∅
    rwa [labels_empty,labels_empty] at h
  rw [cmi_log X hν (inside_truth.mpr hp) hi (inside_fresh.mpr ha) (old_fresh ..) hb]
  simp only [ht,conditional_windows]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable
end
