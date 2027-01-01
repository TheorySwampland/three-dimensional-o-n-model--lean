module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The opposite direction costs a fixed factor for both the full state and any larger reference cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r n : ℕ}
    {A : Type} [Fintype A] (Z : A → Observable)

open WallGate

theorem forward (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r → ∀ X : Observable,
      IsBoundedObservable X → DependsOn X (box r : Set Site) →
      (∫ σ, |X σ| ∂ν.toMeasure) ≤ C * (∫ σ, |X σ| ∂(freeCube r).toMeasure) ∧
      ∀ n, r ≤ n → (∫ σ, |X σ| ∂(freeCube n).toMeasure) ≤
        C * (∫ σ, |X σ| ∂(freeCube r).toMeasure) := by
  obtain ⟨C,hC,h⟩ := heatedPinning Current.bounded_twist
  refine ⟨C,hC,?_⟩
  intro r hr X hx hs
  have hc := (h betaChi Threshold.betaChi_pos.le le_rfl r hr).1
  refine ⟨?_,fun _ hn => cube_comparison hc hC hr hn hx hs⟩
  have hf : ∀ᶠ m : ℕ in atTop, WallGate.Family (box m) (fun _ : Unit => box (4*r))
      (fun _ => box r) (fun _ => cubeWall (4*r)) := by
    filter_upwards [eventually_ge_atTop (4*r)] with m hm
    exact ⟨fun _ => Cut.box_subset hm,fun _ _ hij => (hij (Subsingleton.elim _ _)).elim,
      fun _ => Cut.box_subset (by omega),fun _ => Finset.sdiff_subset,
      fun _ => cube_disjoint hr,fun _ => Finset.inter_subset_left.trans (cube_inside (by omega))⟩
  have ht := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  simpa only [Fintype.prod_unique] using
    limit_estimate Threshold.betaChi_pos.le (fun m => ⟨0,origin_mem m⟩)
      (C := fun _ => C) (fun _ => hC) ht (μ := fun _ => freeCube r)
      (fun _ => tendsto_const_nhds) hf (A := fun _ => (box r : Set Site))
      (.of_forall fun _ _ => Set.inter_subset_left) (.of_forall fun _ _ => hc)
      (F := fun _ => X) (fun _ => hx) (fun _ => hs)

theorem forward_wall (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r n : ℕ}, 0 < r → r ≤ n → ∀ Z : A → Observable,
      (∀ i, IsBoundedObservable (Z i)) → (∀ i, DependsOn (Z i) (box r : Set Site)) →
      ∑ i, wallReading ν (Z i) r ≤ C * ∑ i, prediction (Z i) r ∧
      ∑ i, wallReading (freeCube n) (Z i) r ≤ C * ∑ i, prediction (Z i) r := by
  obtain ⟨C,hC,h⟩ := forward hν
  refine ⟨C,hC,?_⟩
  intro r n hr hn Z hb hs
  simp only [Finset.mul_sum]
  have he (i : A) := h r hr _ ((hb i).gibbsAverage _)
    ((wall_dependsOn hr (hb i).1 (hs i)).mono (Finset.coe_subset.mpr Finset.sdiff_subset))
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [prediction_wall (hb i).1]
    exact (he i).1
  refine Finset.sum_le_sum fun i _ => ?_
  rw [prediction_wall (hb i).1]
  exact (he i).2 n hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer
end
