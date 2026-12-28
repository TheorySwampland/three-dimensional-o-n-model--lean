module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Stop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Estimate

/-! All marked legs obey a common summable estimate above the stopping
scale of the point splitting. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {n : ℕ} {x : Point 2} {y : Config 2 (n+1)} {u v : ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {Z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2}

theorem removed_step (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K₀ m l z)
    (hc : G.IsConformal (fun _ => Δ))
    (B : ℝ) {f : Fin (n+1) → SpinTest 2} {A : Point 2 → Tensor}
    (hf : ∀ b, HasCompactSupport ⇑(f b)) (hA : IsWindow A) :
    ∃ M : ℝ, 0 ≤ M ∧ ShellStep (removed G Δ B f A) M := by
  choose P Q hP hQ hctrl using (control_of_scaling hν hS h hG hc n B)
  obtain ⟨C,hC⟩ := test_bound f
  let U := fun (i : Fin (n+1)) (_ : Fin (n+1) → Fin 2) (a : Mode) =>
    channelCost Δ (P a) (Q a) C f A i a
  have hU (i l a) : 0 ≤ U i l a := channelCost_nonneg (hP a) (hQ a) hC.pos _ _ _ _ _
  refine ⟨∑ i, ∑ l, ∑ a, U i l a, Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ => hU i l a, ?_⟩
  unfold ShellStep
  filter_upwards [self_mem_nhdsWithin, eventually_all.mpr hctrl] with q hq hr j hj
  have hu := shellSize_pos j
  have hh : 0 < 4*shellSize j*q := mul_pos (by positivity) hq
  rw [removed_sub h.moments h.primary hG hf hA hh, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  exact channel_integral (hr a) (by linarith [h.lower]) h.upper hf hC (hP a) (hQ a) hj hA
    (channel_integrable h.moments h.primary hG hf hA hh j i l a)

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
