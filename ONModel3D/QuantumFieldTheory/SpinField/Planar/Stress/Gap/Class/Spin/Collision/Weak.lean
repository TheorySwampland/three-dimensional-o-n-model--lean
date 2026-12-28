module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Profile

/-!
# Weak divergence in either orientation of the shell

A real dilation has the sign of the chosen coordinate difference.
Using the correspondingly signed constant velocity cancels the sign
and the factor in the derivative of the test.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Multiple.Expansion.Window.Table (ringRegion ring_compact ringRegion_neg)
open Grading (Action)
open Tier.Ward (Velocity)
open Stress.Collision
open Tower.Charge (Isolates Adjoins charge Empty)
open WardFlux.Single (Killing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {τ κ : Fin 3 × Fin 3 → ι} {b : ι} {ρ : E → ι} {F : Fin 3 → Fin 3 → E}
    {r t : ℝ} {g : RealTest} {u : Point 2}

theorem standard_injective : Function.Injective (![0,axis 2] : Config 2 2) :=
  Matrix.injective_pair_iff_ne.mpr (WardFlux.Chart.axis_ne 2).symm

theorem far_axis (ht : t ≠ 0) (ht' : |t| ≤ 1) :
    1/4 < radius (t⁻¹ • (axis 2 : Point 2)) := by
  rw [ring_radius,abs_inv,WardFlux.Chart.radius_axis,mul_one]
  exact lt_of_lt_of_le (by norm_num : (1:ℝ)/4 < 1) ((one_le_inv₀ (abs_pos.mpr ht)).mpr ht')

theorem resize_vanishes (ht : t ≠ 0) (ht' : |t| ≤ 1)
    (hs : tsupport ⇑g ⊆ ringRegion) (i : Fin 2) :
    resize t g =ᶠ[𝓝 (![0,axis 2] i)] fun _ => 0 := by
  let p := (![0,axis 2] : Config 2 2) i
  have hp : t⁻¹ • p ∉ tsupport ⇑g := by
    intro h
    obtain ⟨hl,hu⟩ := hs h
    unfold p at *
    fin_cases i
    · norm_num [radius] at hl
    · exact (far_axis ht ht').not_ge hu.le
  have hc : Continuous (fun x : Point 2 => t⁻¹ • x) := by fun_prop
  exact (hc.tendsto p).eventually (notMem_tsupport_iff_eventuallyEq.mp hp)


theorem oriented_divergence (he : Empty H τ) (ht : t ≠ 0) (ht' : |t| ≤ 1)
    (hs : tsupport ⇑g ⊆ ringRegion) (j k l : Fin 3) :
    (∫ x, ∑ i, oriented H τ κ b t i j k l x * wardPartial ℝ i g x) = 0 := by
  have h := he ![κ (k,l),b] standard_injective
    (V := fun _ => t • axis j) contDiff_const (Killing.constant _)
    (resize_smooth t g) (resize_compact ht (ring_compact hs)) (resize_vanishes ht ht' hs)
  rw [charge_scaled H τ _ _ _ (fun _ => axis j) g ht (fun _ => rfl)] at h
  refine Eq.trans ?_ h
  refine integral_congr_ae (.of_forall fun x => ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp only [axis, Pi.single_eq_same, mul_one]
    rfl
  · intro a _ hne
    simp only [axis, Pi.single_eq_of_ne hne,mul_zero,zero_mul]
  · simp

theorem oriented_weak (he : Empty H τ) {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, s n ≠ 0 ∧ |s n| ≤ 1) :
    Weak atTop (fun n => oriented H τ κ b (s n)) := by
  intro f hf j k l
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hs] with n hn
  exact (oriented_divergence he hn.1 hn.2 hf j k l).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin
end
