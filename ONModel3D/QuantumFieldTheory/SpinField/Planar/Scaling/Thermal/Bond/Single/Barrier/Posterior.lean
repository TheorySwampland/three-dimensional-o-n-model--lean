module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.ReadRisk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Truth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation

/-! The posterior of a bounded mark on hidden spins, conditional on a
possibly overlapping combination of white readings and revealed spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

open StatisticalMechanics NonGaussian MeasureTheory
open Equator.Window.Ramp
open Budget.Trial Budget.Trial.Magnetic
open Shell.Fisher (read_integral next_on)
open Stress.Fixed.Gap.Report (Test)
open LayerBridge.Exterior (read)

variable {ν : Channel.State} {X : ℝ} {U J B : Finset Site} {D : Finset White.Tag}
    {F : Pattern 2 B → ℝ}

def expect (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (F : Pattern 2 B → ℝ) (p : Sample) : ℝ :=
  ∫ e, F e ∂Magnetic.reading ν X U J D ∅ p B

theorem expect_test (ν : Channel.State) (X : ℝ) (D : Finset White.Tag) (hB : B ⊆ U \ J)
    (hf : Test F 1) : Test (expect ν X U J D F) 1 := by
  refine ⟨?_, fun _ => hf.mean _⟩
  have hm : Measurable (Function.uncurry (fun p => nextDensity ν X U J D ∅ p B)) :=
    ((measurable_density ..).comp (measurable_fill B)).div
      ((measurable_density ..).comp measurable_fst)
  unfold expect
  simp_rw [integral_reading_density ν X D ∅ _ hB]
  exact ((hm.mul (hf.1.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := reference 2 B)).measurable

theorem expect_on (ν : Channel.State) (X : ℝ) (hd : ∀ j ∈ D, j.1 ∈ U)
    (hB : B ⊆ U \ J) (F : Pattern 2 B → ℝ) : On J D ∅ (expect ν X U J D F) := by
  intro p q h₁ h₂ h₃
  simp only [expect, integral_reading_density ν X D ∅ _ hB]
  exact integral_congr_ae (.of_forall fun e =>
    congrArg (· * F e) (next_on ν X J B hd (by simp) e p q h₁ h₂ h₃))

def mark (F : Pattern 2 B → ℝ) (p : Sample) := F (read B p.1.1)

theorem mark_test (hf : Test F 1) : Test (mark F) 1 :=
  hf.comp ((LayerBridge.Exterior.continuous_read B).measurable.comp measurable_fst.fst)

theorem iterated (hν : ResamplesWindow betaChi U ν) (X : ℝ) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (hB : B ⊆ U \ J) (hf : Test F 1)
    {H : Sample → ℝ} (hh : Test H 1) (ho : On J D ∅ H) :
    (∫ p, mark F p * H p ∂Magnetic.law ν X ∅) =
      ∫ p, expect ν X U J D F p * H p ∂Magnetic.law ν X ∅ := by
  have hk := (mark_test hf).mul hh
  have hu : On (J ∪ B) D ∅ (fun p => mark F p * H p) := by
    intro p q hs hw hb
    exact congrArg₂ (· * ·) (congrArg F (funext fun i => hs i.val
      (Finset.mem_union_right _ i.property)))
      (ho _ _ (fun i hi => hs i (Finset.mem_union_left _ hi)) hw hb)
  refine (read_integral X hν hj (hB.trans Finset.sdiff_subset) hd (by simp)
    hk.1 hu (hk.integrable _)).2.symm.trans ?_
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [expect, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun e => congrArg₂ (· * ·) (congrArg F ?_) ?_)
  · funext i
    exact dite_eq_left i.property
  exact ho _ _ (fun i hi => dite_eq_right (fun h => (Finset.mem_sdiff.mp (hB h)).2 hi))
    (fun _ _ => rfl) (fun _ _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
end
