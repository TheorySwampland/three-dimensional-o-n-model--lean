module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-!
# Two cuts and the four-arm error in a free prediction

The outer event comparison is used on the graph with the inner hole
already present. The same wall density controls the unpunctured law by
a uniform factor, obtained from the reciprocal middle-wall weight.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Construction StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

open WallGate Fourth

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {a C A : ℝ}

private theorem enlarge {t : ℕ} (h : ExteriorWallBound ν q 0 t A) (hle : A ≤ C) :
    ExteriorWallBound ν q 0 t C := by
  intro F H hf hs hh he
  exact (h _ _ hf hs hh he).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (integral_nonneg fun _ => abs_nonneg _))
    (integral_nonneg fun _ => abs_nonneg _))

private theorem move_zero (D : Finset Site) : move 0 D = D := by
  ext x
  simpa using mem_move (Λ := D) 0 x

theorem ArmEstimate.cutControl (h : ArmEstimate a)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) : CutControl ν a := by
  obtain ⟨D, hD, hd⟩ := h
  obtain ⟨C, hC, hc⟩ := cost_inner ht
  obtain ⟨B, hB, hb⟩ := cost_outer ht
  obtain ⟨A, hA, ha⟩ := Arm.collar_cost ht
  refine ⟨max (C * B) A, D, hA.trans_le (le_max_right _ _), hD, ?_⟩
  filter_upwards [hd, hb, eventually_ge_atTop 2] with t hdt hbt hpt L hL
  obtain ⟨q, he, φ, hφ, hq⟩ := exterior_bound hν (by omega) hC hB (hc t hpt) hbt 0
  simp only [move_zero] at hq
  change Tendsto (fun j => punctured t (φ j)) atTop (𝓝 q) at hq
  have h₁ : 4 * t + 1 < 64 * t := by omega
  have h₂ : 64 * t < L := by omega
  exact ⟨q, punctured t (4 * L), density ν t (64 * t) L, enlarge he (le_max_left _ _),
    Fourth.change hν h₁ h₂ hφ hq hA (ha t L (by omega)) (le_max_right _ _),
    wallLoss_limit h₁ hφ hq (hdt L hL)⟩

theorem Arm.BandBound.cutControl (h : Arm.BandBound a) (he : Arm.UncoloredBound)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) : CutControl ν a :=
  (Arm.armEstimate he h).cutControl hν ht

theorem Arm.BandBound.fourth (h : Arm.BandBound a) (he : Arm.UncoloredBound)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) : Fourth ν a :=
  (h.cutControl he hν ht).fourth hν

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
