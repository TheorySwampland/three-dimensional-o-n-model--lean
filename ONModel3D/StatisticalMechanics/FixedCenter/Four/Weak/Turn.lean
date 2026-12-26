module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak.Coefficient
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Identity
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Current

/-! The common weak-plane rotation fixes every strong-axis factor. Its derivative
on the observed coordinate is the complementary weak coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak

open MeasureTheory PhaseDiagram LayerBridge.Capacity
open PhaseDiagram.Length (pole_apply inner_pole)

variable {N : ℕ+} {T I : Type} {a b c d : Fin N} (ℓ : T → I)
  (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)

include hcd in
theorem changes_first (i : T) :
    Changes d c (fun _ => 1) (fun σ => axis ℓ c σ i) (fun σ => axis ℓ d σ i) := by
  intro t σ
  refine (hasDerivAt_turn_coord d c c (fun _ => 1) t σ (ℓ i)).congr_deriv ?_
  simp [axis, generator, Infrared.planeGenerator_apply, inner_pole, pole_apply, hcd]

include hcd in
theorem changes_second (i : T) :
    Changes d c (fun _ => 1) (fun σ => axis ℓ d σ i) (fun σ => -axis ℓ c σ i) := by
  intro t σ
  refine (hasDerivAt_turn_coord d c d (fun _ => 1) t σ (ℓ i)).congr_deriv ?_
  simp [axis, generator, Infrared.planeGenerator_apply, inner_pole, pole_apply, hcd.symm]

include hbc hbd in
theorem changes_fixed (i : T) :
    Changes d c (fun _ => 1) (fun σ => axis ℓ b σ i) (fun _ => 0) := by
  intro t σ
  refine (hasDerivAt_const t (axis ℓ b σ i)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => ?_)
  exact turn_other hbd hbc _ z σ (ℓ i)

variable [Fintype T] (S : Finset T) (w : T → ℝ) (i : S) (ξ : S → ℝ)

include hbc hbd in
theorem changes_weighted : Changes d c (fun _ => 1) (weighted ℓ b w) (fun _ => 0) := by
  intro t σ
  refine (hasDerivAt_const t (weighted ℓ b w σ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => ?_)
  exact Finset.sum_congr rfl fun k _ => congrArg (w k * ·) (turn_other hbd hbc _ z σ (ℓ k))

/-- The variation of the recorded density times the three transverse factors. -/
def variation (S : Finset T) (ℓ : T → I) (b c d : Fin N) (w : T → ℝ)
    (i : S) (ξ : S → ℝ) (σ : I → Spin N) : ℝ :=
  (∑ j : S, (ξ j - axis ℓ c σ j) *
    (amplitude S ℓ b c w i ξ σ * axis ℓ d σ i * axis ℓ d σ j)) -
    axis ℓ c σ i * amplitude S ℓ b c w i ξ σ

include hbc hbd hcd in
theorem changes_probe :
    Changes d c (fun _ => 1) (fun σ => amplitude S ℓ b c w i ξ σ * axis ℓ d σ i)
      (variation S ℓ b c d w i ξ) := by
  intro t σ
  let U (z : ℝ) := turn d c (fun _ => 1) z σ
  have hh := hasDerivAt_phi S (Y := fun z => axis ℓ c (U z)) (Y' := axis ℓ d (U t))
    (fun j => changes_first ℓ hcd j t σ) ξ
  have hw := changes_fixed ℓ hbc hbd i t σ
  have hv := changes_weighted ℓ hbc hbd w t σ
  have hz := changes_second ℓ hcd i t σ
  refine (((hh.fun_mul hw).fun_mul hv).fun_mul hz).congr_deriv ?_
  dsimp only [variation, amplitude, U]
  simp only [mul_zero, add_zero, Finset.mul_sum, Finset.sum_mul]
  rw [sub_eq_add_neg]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak
end
