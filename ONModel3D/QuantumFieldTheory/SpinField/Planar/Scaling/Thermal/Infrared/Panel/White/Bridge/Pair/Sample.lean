module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Pair.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Limit
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Tactic.Linarith

/-! The cost gap compares the two noisy readings after exact angles on S have been read. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Pair

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open Gap.Report (Test)

open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Equator.Window.Ramp Finset
open Ramp.White (same base Sample)
open Scaling.Equator.Window.Ramp.Dual (Uses)
open Scaling.Equator.Window.Bridge (cmi_excess excess)

variable {β X : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {L R : Ramp.Panel}

private abbrev observed (S : Finset Site) :=
  MeasurableSpace.comap (fun p : Sample => read S p.1) inferInstance

theorem sample (hν : IsFreeBoundaryState β ν) (hd : Disjoint L.support R.support)
    (S : Finset Site) {F : Sample → ℝ} (hf : Test F 1) (hu : Uses same R.read F) :
    ∃ q : Sample → ℝ, Test q 1 ∧ Uses same (truth S) q ∧
      ∀ Z : Sample → ℝ, Test Z 1 → Uses same L.read Z →
        ((∫ p, Z p * F p ∂Ramp.White.law ν X) - (∫ p, Z p * q p ∂Ramp.White.law ν X))^2 ≤
          16 * cmi (Ramp.White.H ν X) L.read (truth S) R.read := by
  have hm : observed S ≤ (inferInstance : MeasurableSpace Sample) :=
    (show Measurable (fun p : Sample => read S p.1) from (continuous_read S).measurable.comp measurable_fst).comap_le
  have he (g : Sample → ℝ) (hg : Measurable[observed S] g) : Uses same (truth S) g := by
    intro x y hxy
    apply hg.factorsThrough
    exact funext fun i => hxy (Sum.inl i.val) ((mem_truth _ _).mpr i.property)
  have hq (g : Sample → ℝ) (hg : Measurable g) (hk : Uses same (truth S) g) :
      Measurable[observed S] g := by
    obtain ⟨f,hf,rfl⟩ := Ramp.White.truth_factor hg hk
    exact hf.comp (show @Measurable _ _ (observed S) _ (fun p : Sample => read S p.1) from
      measurable_iff_comap_le.mpr le_rfl)
  have hi : Disjoint (truth S ∪ L.read) R.read :=
    disjoint_union_left.mpr ⟨truth_read _ _,Ramp.read_disjoint hd⟩
  obtain ⟨q,hq,hv,h⟩ := decision (Coupling.panel R) (Coupling.finite hν X)
    subset_union_left hi hm he hq hf hu
  refine ⟨q,hq,hv,fun Z hz hs => ?_⟩
  rw [cmi_excess _ _ (Ramp.read_disjoint hd),excess,union_comm L.read (truth S)]
  exact h Z hz (hs.mono subset_union_right)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Pair
