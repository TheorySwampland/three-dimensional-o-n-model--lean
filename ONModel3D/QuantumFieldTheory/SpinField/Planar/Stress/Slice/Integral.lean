module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular

/-! # Smeared lattice pairs at positive physical separation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

namespace ContactGrid
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {D : Calibration} {n : ℕ}

variable {f : Fin n → SpinTest 2} {A : Point 2 → Tensor} {m : Config 2 (n+1) → ℝ}

/-- The sampled sites may coincide at distinct physical positions. -/
theorem magneticPair_gridSum (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (t : Spacing)
    (l : Fin n → Fin 2) (j : Fin 3) (s : Bool) (i : Fin 2)
    {w : Config 2 (n+1) → ℝ} (hw : Continuous w) (hf : HasCompactSupport w) :
    let v := (Real.sqrt 2 * t.val) • faceDirection j s
    Tendsto (fun R => gridSum (ratioMesh t R) w (magneticPair ν z t R l j s i)) atTop
      (𝓝 (∫ y, w y * K (n+2) (Fin.cons i (Fin.cons i l))
        (Insertion.pairConfig v (y 0, Fin.tail y)))) := by
  let v := (Real.sqrt 2 * t.val) • faceDirection j s
  have hv : v ≠ 0 :=
    smul_ne_zero (mul_ne_zero (by positivity) t.property.ne') (faceDirection_ne_zero j s)
  obtain ⟨C, _, hC⟩ := magneticPair_bound hν hS h (show 2 * Δ < 2 by linarith [h.upper]) t j s n
  have hi := twoVertex_integrable (p := 2) (by norm_num) (by norm_num) v n
  have hE : LocallyIntegrable (fun y : Config 2 (n+1) =>
      C * ∏ k, twoVertex 2 v (y 0) (Fin.tail y) k) :=
    locallyIntegrable_iff.mpr fun _ hL => (hi.integrableOn_isCompact hL).const_mul C
  refine gridSum_of_envelope (ratioMesh_vanishing t) hw hf hE ?_
    (magneticPair_tendsto hν hS h t l j s i)
  filter_upwards [hC] with R hR
  filter_upwards [ae_splitSites hv n] with y hy
  rw [Real.norm_eq_abs]
  exact hR l i y hy

theorem splitLattice_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (t : Spacing)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hm : Continuous m) :
    Tendsto (fun R => splitLattice ν Δ B z t R f A m) atTop
      (𝓝 (∫ p : Point 2 × Config 2 n, m (Fin.cons p.1 p.2) *
        magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) p)) := by
  rw [splitIntegral_eq_sum B t h.moments h.primary hf hA hm]
  simp only [splitLattice_eq_sum ν Δ B z t _ hf hA m]
  exact tendsto_finsetSum Finset.univ fun l _ => tendsto_finsetSum Finset.univ fun b _ =>
    (tendsto_finsetSum Finset.univ fun j _ => tendsto_finsetSum Finset.univ fun s _ =>
      (tendsto_finsetSum Finset.univ fun i _ =>
        magneticPair_gridSum hν hS h t l j s i (continuous_testWeight hA hm f l b)
          (compact_testWeight hf hA m l b)).const_mul _).const_mul _

private theorem weighted_row (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (t : Spacing) (R : ℕ+)
    (l : Fin n → Fin 2) (b : Fin 3 × Fin 3) (w : Config 2 (n+1) → ℝ) :
    gridSum (ratioMesh t R) w (word ν Δ B z D (ratioMesh t R) 0
      (slots (fun _ => .growing (fun _ => R)) l b)) =
      splitRatio z D Δ (partOf b) t R * gridSum (ratioMesh t R) w
        (splitMagnetic ν Δ B z t R (Insertion.pair b) l) := by
  rw [← gridSum_const_mul]
  congr 1
  funext X
  simpa only [component_pair, slots] using
    word_growing_magnetic ν Δ B z D t R (Insertion.pair b) (partOf b) l X

/-- The two cubic changes of unit converge separately. No restriction
on collisions with the magnetic tests enters the row limit. -/
theorem lattice_fixed_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (t : Spacing) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hm : Continuous m) :
    Tendsto (fun R => lattice ν Δ B z D (ratioMesh t R) 0 (fun _ => .growing (fun _ => R))
      f A m) atTop (𝓝 (∫ p : Point 2 × Config 2 n, m (Fin.cons p.1 p.2) *
        magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) p)) := by
  rw [splitIntegral_eq_sum B t h.moments h.primary hf hA hm]
  unfold lattice
  refine tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun b _ => ?_
  have hc := compact_testWeight hf hA m l b
  have ht := (tendsto_splitRatio hν hS h hD (partOf b) t).mul
    ((tendsto_finsetSum Finset.univ fun j _ => tendsto_finsetSum Finset.univ fun s _ =>
      (tendsto_finsetSum Finset.univ fun i _ =>
        magneticPair_gridSum hν hS h t l j s i (continuous_testWeight hA hm f l b) hc).const_mul
          (weight (Insertion.pair b) j s)).const_mul
      (-(3 * Δ) / (8 * Real.pi * B) * ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2)))
  rw [one_mul] at ht
  refine ht.congr fun R => ?_
  rw [weighted_row]
  unfold splitMagnetic
  simp only [gridSum_const_mul, gridSum_finsetSum _ hc]

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
