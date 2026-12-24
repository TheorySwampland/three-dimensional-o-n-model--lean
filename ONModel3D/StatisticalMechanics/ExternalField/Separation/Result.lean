module

public import ONModel3D.StatisticalMechanics.ExternalField.Separation.Vanish
public import ONModel3D.StatisticalMechanics.ExternalField.Separation.Cylinder
public import ONModel3D.StatisticalMechanics.Recovery

/-! One-sided comparison of all small window factors identifies the law of
the components orthogonal to the free axis, hence the law of the folded
configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open MeasureTheory
open PhaseDiagram
open QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.Critical.Replacement (continuous_positive)

namespace Separation

variable {N : ℕ+} {a : Fin N} {S : Finset Site} {r : ℝ}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Extend coefficients on the slots by zero. -/
def spread (x : Slot a S → ℝ) : Profile N := fun s j =>
  if h : s ∈ S ∧ j ≠ a then x (⟨s,h.1⟩,⟨j,h.2⟩) else 0

theorem spread_slot (x : Slot a S → ℝ) (s : ↥S) (j : {j : Fin N // j ≠ a}) :
    spread x s.val j.val = x (s,j) :=
  dite_eq_left ⟨s.property,j.property⟩

theorem spread_axis (x : Slot a S → ℝ) (s : Site) : spread x s a = 0 :=
  dite_eq_right fun h => h.2 rfl

theorem spread_outside (x : Slot a S → ℝ) {s : Site} (hs : s ∉ S) : spread x s = 0 :=
  funext fun _ => dite_eq_right fun h => hs h.1

theorem spread_mem (x : Slot a S → ℝ) {T : Set ℝ} (h0 : 0 ∈ T) (hx : ∀ p, x p ∈ T)
    (s : Site) (j : Fin N) : spread x s j ∈ T := by
  unfold spread
  split
  · exact hx _
  · exact h0

theorem isWindow_spread (hr : 0 ≤ r) {x : Slot a S → ℝ} (hx : ∀ p, |x p| ≤ r)
    {l : ℝ} (hl : l ∈ Set.Icc 0 r) :
    IsWindow a r S (spread x) (spread fun _ : Slot a S => l) where
  axis_field := spread_axis x
  axis_pin := spread_axis _
  field_le := spread_mem x (T := {t | |t| ≤ r}) (by simpa using hr) hx
  pin_mem := spread_mem _ ⟨le_rfl,hr⟩ fun _ => hl
  field_support _ hs := spread_outside x hs
  pin_support _ hs := spread_outside _ hs

theorem windowTest_spread (x : Slot a S → ℝ) (l : ℝ) (σ : SpinConfiguration N) :
    windowTest S (spread x) (spread fun _ : Slot a S => l) σ =
      penalized coordinate l x (folded a S σ) := by
  rw [penalized_apply]
  refine congrArg Real.exp ?_
  change (∑ s ∈ S, ∑ j, _) = _
  rw [Fintype.sum_prod_type,← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_eq_add_sum_subtype_ne _ a]
  simp only [spread_axis,zero_mul,sub_zero,zero_add,spread_slot,coordinate_folded]

/-- Difference of the two folded laws as a functional on patterns. -/
def difference (a : Fin N) (S : Finset Site) (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    C(↥(cap a S),ℝ) →L[ℝ] ℝ :=
  (testIntegral ν.toMeasure - testIntegral μ.toMeasure).comp
    (ContinuousMap.compCLM ℝ ℝ (folded a S))

theorem difference_apply (f : C(↥(cap a S),ℝ)) :
    difference a S μ ν f = (∫ σ, f (folded a S σ) ∂ν.toMeasure) -
      ∫ σ, f (folded a S σ) ∂μ.toMeasure := rfl

theorem difference_eq_zero (hr : 0 < r)
    (h : ∀ z l : Profile N, IsWindow a r S z l →
      ∫ σ, windowTest S z l σ ∂μ.toMeasure ≤ ∫ σ, windowTest S z l σ ∂ν.toMeasure) :
    difference a S μ ν = 0 := by
  refine Laplace.eq_zero (F := coordinate) (β := r/(8*(Fintype.card (Slot a S)+1)))
    (by positivity) coordinate_separates (vanish abs_coordinate_le ?_ hr ?_)
  · simp [difference_apply]
  · intro x hx l hl
    rw [difference_apply,sub_nonneg]
    simpa only [windowTest_spread] using h _ _ (isWindow_spread hr.le hx hl)

end Separation

open Separation

/-- If every small window has a larger mean under `ν` than under `μ`, the two
states agree after the sign of the free component is folded. -/
theorem positive_law_eq {N : ℕ+} {a : Fin N} {r : ℝ} (hr : 0 < r)
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    (h : ∀ (S : Finset Site) (z l : Profile N), IsWindow a r S z l →
      ∫ σ, windowTest S z l σ ∂μ.toMeasure ≤ ∫ σ, windowTest S z l σ ∂ν.toMeasure) :
    μ.map (Replacement.positive (unit a)) = ν.map (Replacement.positive (unit a)) := by
  apply ext_of_observe
  intro S F
  let f : C(↥(cap a S),ℝ) := F.comp ⟨Subtype.val,continuous_subtypeVal⟩
  have he := DFunLike.congr_fun (difference_eq_zero hr (h S)) f
  rw [difference_apply,zero_apply,sub_eq_zero] at he
  have hm (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      (∫ σ, observe F σ ∂(ρ.map (Replacement.positive (unit a))).toMeasure) =
        ∫ σ, f (folded a S σ) ∂ρ.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (continuous_positive _).aemeasurable (observe F).continuous.aestronglyMeasurable]
    rfl
  rw [hm,hm,he]

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
