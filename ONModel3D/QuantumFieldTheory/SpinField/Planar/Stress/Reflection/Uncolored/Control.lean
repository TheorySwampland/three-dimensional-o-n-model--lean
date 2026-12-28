module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Inner.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Low.Control
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# Wall losses for an exterior law

Choose one subsequential limit of punctured free cubes for each
hole. The same law satisfies the exterior product bound and the loss
estimate at every sufficiently distant wall.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Construction Construction.WallGate StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {t s : ℕ}
    {φ : ℕ → ℕ} {a C d : ℝ}

theorem loss_limit (hν : IsFreeBoundaryState betaChi ν) (hs : 4*t+1 < s) (hφ : StrictMono φ)
    (hq : Tendsto (fun j => punctured t (φ j)) atTop (𝓝 q))
    (hl : ∀ᶠ n in atTop, WallLoss (Report.freeLaw (box n)) (punctured t n) s C d) :
    WallLoss ν q s C d := by
  intro F hm hx hv
  have hf : IsBoundedObservable F :=
    ⟨hm, 1, fun σ => by rcases hv σ with h | h <;> simp [h]⟩
  refine le_of_tendsto_of_tendsto (Fourth.tendsto_wall hs hφ hq hf hx)
    ((((Fourth.tendsto_free hν hf hx).comp hφ.tendsto_atTop).const_mul C).add_const d) ?_
  filter_upwards [hφ.tendsto_atTop.eventually hl] with j hj
  exact hj F hm hx hv

private theorem move_center (D : Finset Site) : move 0 D = D := by
  ext x
  simpa using mem_move (Λ := D) 0 x

theorem BoundAll.uniformTail (hb : BoundAll a) (hν : IsFreeBoundaryState betaChi ν)
    (h : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∃ q, ExteriorWallBound ν q 0 t C ∧
      ∀ s : ℕ, 512*t ≤ s → WallLoss ν q s C (C * ((t : ℝ) / s) ^ a) := by
  obtain ⟨D, hD, hd⟩ := hb.innerLoss h
  obtain ⟨A, hA, ha⟩ := heatedPinning h
  refine ⟨max (A*A) D, hD.trans_le (le_max_right _ _), ?_⟩
  filter_upwards [hd, eventually_gt_atTop 0] with t hdt ht
  obtain ⟨hi, ho⟩ := ha betaChi Threshold.betaChi_pos.le le_rfl t ht
  obtain ⟨q, he, φ, hφ, hq⟩ := exterior_bound hν ht hA hA hi ho 0
  simp only [move_center] at hq
  change Tendsto (fun j => punctured t (φ j)) atTop (𝓝 q) at hq
  refine ⟨q, ?_, ?_⟩
  · intro F H hf hs hh hH
    exact (he _ _ hf hs hh hH).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun _ => abs_nonneg _))
      (integral_nonneg fun _ => abs_nonneg _))
  · intro s hs
    have hl := loss_limit hν (by omega : 4*t+1 < s) hφ hq
      ((eventually_ge_atTop (4*s)).mono (fun n hn => hdt s hs n hn))
    intro F hm hx hv
    have hp (σ) : 0 ≤ F σ := by rcases hv σ with e | e <;> simp [e]
    exact (hl F hm hx hv).trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (integral_nonneg hp))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

theorem BoundAll.tailControl (hb : BoundAll a) (hν : IsFreeBoundaryState betaChi ν)
    (h : Current.BoundedTwist) : TailControl ν a := by
  obtain ⟨C, hC, hc⟩ := hb.uniformTail hν h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc] with t ht s hs
  obtain ⟨q, he, hl⟩ := ht
  exact ⟨q, he, hl s hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
