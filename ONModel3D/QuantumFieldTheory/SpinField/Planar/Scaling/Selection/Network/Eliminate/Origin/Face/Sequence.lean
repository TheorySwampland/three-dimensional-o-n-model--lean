module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face.Sequence.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Embedding
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Uniformly bounded sections for erased free-wall sequences. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face

open Filter MeasureTheory NonGaussian StatisticalMechanics Stress.Fixed
open Stiffness.Markov (reindex)
open Equator.Loop.Time.Light
open Outside (turn)

local notation "Ω" => SpinConfiguration 2

/-- On the fine-mesh tail, one bounded section simultaneously represents
the wall input and its deleted preparation at the actual face. -/
theorem sequence {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    {r h : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (hh : ∀ᶠ i in atTop, 64 * r i + 1 < h i)
    (X : ∀ i, Wall.Test (r i)) {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M) :
    ∃ (v : Ultra.sections (Plane.family ν)) (F : ℕ → Observable) (D : ℝ), 0 ≤ D ∧
      ∀ᶠ i in atTop,
        IsBoundedObservable (F i) ∧ DependsOn (F i) (box (128 * r i + 1) : Set Site) ∧
        (∀ σ, |F i σ| ≤ D) ∧ ‖v.val i‖ = Shell.mirror ν (X i).val (h i) ∧
        (⇑(v.val i).val =ᵐ[ν.toMeasure] fun σ =>
          (ν.toMeasure[(X i).val ∘ reindex (turn (h i)) | Recovery.Plane.face] σ : ℂ)) ∧
        (⇑(v.val i).val =ᵐ[ν.toMeasure] fun σ =>
          (ν.toMeasure[(Deletion.normalized ν (64 * r i) * F i) ∘ reindex (turn (h i)) |
            Recovery.Plane.face] σ : ℂ)) := by
  classical
  obtain ⟨C, hC, hprep⟩ := Deletion.prepare hν
  obtain ⟨K, hK, hmirror⟩ := Shell.mirror_bound_of_twist hν Current.bounded_twist
  let P (i : ℕ) (v : Plane.Whole ν) (F : Observable) : Prop :=
    ‖v‖ ≤ K * M ∧ IsBoundedObservable F ∧ DependsOn F (box (128 * r i + 1) : Set Site) ∧
      (∀ σ, |F σ| ≤ C * M) ∧ ‖v‖ = Shell.mirror ν (X i).val (h i) ∧
      (⇑v.val =ᵐ[ν.toMeasure] fun σ =>
        (ν.toMeasure[(X i).val ∘ reindex (turn (h i)) | Recovery.Plane.face] σ : ℂ)) ∧
      (⇑v.val =ᵐ[ν.toMeasure] fun σ =>
        (ν.toMeasure[(Deletion.normalized ν (64 * r i) * F) ∘ reindex (turn (h i)) |
          Recovery.Plane.face] σ : ℂ))
  have he : ∀ᶠ i in atTop, ∃ (v : Plane.Whole ν) (F : Observable), P i v F := by
    filter_upwards [hr.eventually hprep, hr.eventually_ge_atTop 1, hh, hx] with i hi hri hhi hxi
    obtain ⟨F, hF, hf, hbound, hpair⟩ := hi (X i)
    obtain ⟨v, hv, hvX, hvF⟩ := of_preparation hν (by omega : r i ≤ h i)
      (by omega : 64 * r i < h i) (X i) hF hpair
    have hmem : MemLp (X i).val 2 ν.toMeasure := by
      obtain ⟨B, hB⟩ := (X i).property.1.2
      exact MemLp.of_bound (X i).property.1.1.aestronglyMeasurable B
        (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hB σ))
    have hb := hmirror (r i) hri (X i).val (X i).property.1.1 hmem (X i).property.2
      (h i) (by omega)
    refine ⟨v, F, ?_, hF, ?_, fun σ => (hbound σ).trans ?_, hv, hvX, hvF⟩
    · exact hv.trans_le (hb.trans (mul_le_mul_of_nonneg_left hxi hK.le))
    · refine hf.mono (Finset.coe_subset.mpr (Finset.sdiff_subset.trans ?_))
      exact Critical.Cut.box_subset (by omega)
    · exact mul_le_mul_of_nonneg_left hxi hC.le
  let V (i : ℕ) : Plane.Whole ν := if hi : ∃ v F, P i v F then hi.choose else 0
  let F (i : ℕ) : Observable := if hi : ∃ v F, P i v F then hi.choose_spec.choose else 0
  have hVF (i : ℕ) (hi : ∃ v F, P i v F) : P i (V i) (F i) := by
    simp only [V, F, dite_eq_left hi]
    exact hi.choose_spec.choose_spec
  have hbV (i : ℕ) : ‖V i‖ ≤ K * M := by
    by_cases hi : ∃ v F, P i v F
    · exact (hVF i hi).1
    · simpa only [V, dite_eq_right hi, norm_zero] using mul_nonneg hK.le hM
  let v : Ultra.sections (Plane.family ν) := ⟨V, K * M, hbV⟩
  exact ⟨v, F, C * M, mul_nonneg hC.le hM, he.mono fun i hi => (hVF i hi).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face
