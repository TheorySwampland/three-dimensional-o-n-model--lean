module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Density
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Exterior.Observation
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A Schwartz cutoff at infinity preserves the hole about the origin.
Thus a continuous exterior reading is measurable in the record generated
by compact windows on any strictly larger exterior region. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Density

open QuantumFieldTheory.SpinField Planar Planar.Scaling Thermal
open Critical Critical.Interaction Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open scoped Topology

variable {a r : ℝ} {Y : Bond.Test}

private theorem compact_eval {s : Spacing} (ha : a < s.val) (g : Bond.OutsideTest s) :
    Measurable[info {x | a < radius x}] (fun ω : Field 2 => ω g.val) := by
  let b : ContDiffBump (0 : Point 2) := ⟨1,2,one_pos,one_lt_two⟩
  let t : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  let f (n : ℕ) := SchwartzMap.smulLeftCLM (SpinSpace 2)
    (fun x : Point 2 => b (t n • x)) g.val
  have hs : tsupport ⇑g.val ⊆ {x | a < radius x} := by
    have h : tsupport ⇑g.val ⊆ {x | s.val ≤ radius x} :=
      closure_minimal (fun x hx => le_of_not_gt (fun h => hx (g.property x h)))
        (isClosed_le continuous_const Collision.radius_continuous)
    exact fun x hx => ha.trans_le (h hx)
  let _ : MeasurableSpace (Field 2) := info {x | a < radius x}
  refine measurable_of_tendsto_metrizable (f := fun n (ω : Field 2) => ω (f n)) ?_ ?_
  · intro n
    have hc : HasCompactSupport (fun x : Point 2 => b (t n • x)) :=
      b.hasCompactSupport.comp_smul (show t n ≠ 0 by unfold t; positivity)
    have he : ⇑(f n) = (fun x : Point 2 => b (t n • x)) • ⇑g.val :=
      SchwartzMap.smulLeftCLM_apply (hc.hasTemperateGrowth
        (b.contDiff.comp (contDiff_const_smul _))) _
    exact evaluate (by rw [he]; exact hc.smul_right)
      (by rw [he]; exact (tsupport_smul_subset_right (fun x : Point 2 => b (t n • x)) ⇑g.val).trans hs)
  · have ht : Tendsto f atTop (𝓝 g.val) :=
      (SchwartzMap.tendsto_smulLeftCLM_comp_smul b.contDiff b.hasCompactSupport
        b.eventuallyEq_one g.val).comp tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_pi_nhds.mpr fun ω => (ω.continuous.tendsto _).comp ht

theorem exterior_measurable (hr : 0 < r) (ha : a < r) (h : Bond.Single.Outside r Y) :
    Measurable[info {x | a < radius x}] Y := by
  let s : Spacing := ⟨r,hr⟩
  have ho : Bond.Outside s Y :=
    fun ω η he => h ω η fun g hg => he ⟨g,fun x hx => hg x hx.le⟩
  exact ho.measurable.mono (iSup_le fun g => (compact_eval ha g).comap_le) le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Density
