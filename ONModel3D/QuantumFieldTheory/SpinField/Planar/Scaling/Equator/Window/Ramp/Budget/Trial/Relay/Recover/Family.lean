module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover.Tests
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover.Partition

/-! Each continuous partition of a spin window gives a centered
sign-even family with sum of absolute values at most two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Qualification (amplitude)
open Plan.Scale (State)
open Stress.Fixed (Observable)
open Smoothing.Spacing (Family)
open LayerBridge.Exterior (read)
open Distance (table)

variable {ν : State} {o u : Site} {A : ℝ} {r d b s : ℕ}
open LayerBridge.Exterior (continuous_read)

/-- Read the complete spin pattern and forget its common sign. -/
def symm (f : C(Pattern 2 (box r), ℝ)) (σ : SpinConfiguration 2) :=
  (f (read (box r) σ) + f (read (box r) (turn (-1) σ))) / 2

def test (ν : State) (f : C(Pattern 2 (box r), ℝ)) (σ : SpinConfiguration 2) :=
  symm f σ - ∫ y, f y ∂base ν (box r)

theorem continuous_symm (f : C(Pattern 2 (box r), ℝ)) : Continuous (symm f) := by
  have ht : Continuous (turn (-1)) := continuous_curry (-1 : Circle) continuous_turn
  have hf := f.continuous.comp (continuous_read _)
  exact (hf.add (hf.comp ht)).div_const _

theorem continuous_test (ν : State) (f : C(Pattern 2 (box r), ℝ)) :
    Continuous (test ν f) := (continuous_symm f).sub continuous_const

theorem test_even (ν : State) (f : C(Pattern 2 (box r), ℝ)) (σ : SpinConfiguration 2) :
    test ν f (rotateConfig (XY.spinMul (-1)) σ) = test ν f σ := by
  have he : turn (-1) (turn (-1) σ) = σ := by
    funext x
    simp [turn]
  rw [← turn_rotate, test, test, symm, symm, he, add_comm]

theorem test_local (ν : State) (f : C(Pattern 2 (box r), ℝ)) :
    DependsOn (test ν f) (box r : Set Site) := by
  intro σ τ h
  have hr : read (box r) σ = read (box r) τ := funext fun i => h _ i.property
  have ht : read (box r) (turn (-1) σ) = read (box r) (turn (-1) τ) := by
    funext i
    simp only [LayerBridge.Exterior.read, turn, h i.val i.property]
  rw [test, test, symm, symm, hr, ht]

theorem test_center (hν : IsFreeBoundaryState betaChi ν) (f : C(Pattern 2 (box r), ℝ)) :
    (∫ σ, test ν f σ ∂ν.toMeasure) = 0 := by
  let U := XY.spinMul (-1)
  let g (σ : SpinConfiguration 2) := f (read (box r) σ)
  have hg : Continuous g := f.continuous.comp (continuous_read _)
  have he : (∫ σ, g (rotateConfig U σ) ∂ν.toMeasure) = ∫ σ, g σ ∂ν.toMeasure := by
    have hu : (∫ σ, g σ ∂(rotateLaw U ν).toMeasure) = ∫ σ, g σ ∂ν.toMeasure := by
      rw [rotate_free U hν]
    rwa [rotateLaw, ProbabilityMeasure.toMeasure_map, integral_map
      (rotateConfig U).measurable.aemeasurable hg.aestronglyMeasurable] at hu
  have hj : Integrable (fun σ => g (rotateConfig U σ)) ν.toMeasure :=
    (hg.comp (rotateConfig U).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi := hg.integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  have hv : (∫ y, f y ∂base ν (box r)) = ∫ σ, g σ ∂ν.toMeasure :=
    integral_map (continuous_read _).measurable.aemeasurable f.continuous.aestronglyMeasurable
  rw [show test ν f = fun σ => symm f σ - ∫ y, f y ∂base ν (box r) from rfl,
    integral_sub ((continuous_symm f).integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _), integral_const, probReal_univ, one_smul, hv, sub_eq_zero]
  simp only [symm, turn_rotate]
  change (∫ σ, (g σ + g (rotateConfig U σ)) / 2 ∂ν.toMeasure) = _
  rw [integral_div, integral_add hi hj, he, add_self_div_two]

variable {ι : Type} [Fintype ι] {φ : ι → C(Pattern 2 (box r), ℝ)}

theorem Bins.family (h : Bins φ) (hν : IsFreeBoundaryState betaChi ν) :
    Family ν r (fun i => test ν (φ i)) where
  continuous _ := continuous_test _ _
  localize _ := test_local _ _
  centered _ := test_center hν _
  even _ := test_even _ _
  bound σ := by
    have hi (i) : Integrable (φ i) (base ν (box r)) :=
      (φ i).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hj (i) : 0 ≤ symm (φ i) σ :=
      div_nonneg (add_nonneg (h.pos _ _) (h.pos _ _)) zero_le_two
    have hb (i) : |test ν (φ i) σ| ≤ symm (φ i) σ + ∫ y, φ i y ∂base ν (box r) :=
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hj i),
        abs_of_nonneg (integral_nonneg (h.pos i))])
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i).trans_eq ?_
    rw [Finset.sum_add_distrib, ← integral_finsetSum _ fun i _ => hi i]
    simp only [symm, ← Finset.sum_div, Finset.sum_add_distrib, h.sum, integral_const,
      probReal_univ, one_smul, one_add_one_eq_two]
    norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover
end
