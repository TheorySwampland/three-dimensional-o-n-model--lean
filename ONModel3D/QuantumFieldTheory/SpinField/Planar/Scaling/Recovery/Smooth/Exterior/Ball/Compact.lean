module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Record
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Removing the compact-support restriction from the magnetic record

Smooth radial cutoffs converge in the Schwartz topology and preserve
pointwise vanishing off the prescribed set. This identifies the entire
information, including on an unbounded exterior region.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball

open Critical MeasureTheory Filter QFTInfra.Foundation

abbrev Compact (U : Set (Point 2)) :=
  {f : SpinTest 2 // HasCompactSupport ⇑f ∧ ∀ x ∉ U, f x = 0}

def read (U : Set (Point 2)) (ω : Field 2) (f : Compact U) := ω f.val

theorem read_measurable (U : Set (Point 2)) : Measurable (read U) :=
  Measurable.of_eval fun f => (continuous_eval_const f.val).measurable

theorem compact_information (U : Set (Point 2)) :
    information U = MeasurableSpace.comap (read U) inferInstance := by
  apply le_antisymm
  · let _ : MeasurableSpace (Field 2) := MeasurableSpace.comap (read U) inferInstance
    apply Measurable.comap_le
    refine Measurable.of_eval fun f => ?_
    let b : ContDiffBump (0 : Point 2) := ⟨1,2,one_pos,one_lt_two⟩
    let e (n : ℕ) : ℝ := 1 / (n+1:ℝ)
    let F (n : ℕ) := SchwartzMap.smulLeftCLM (SpinSpace 2) (fun x => b (e n • x)) f.val
    have ht : Tendsto F atTop (nhds f.val) :=
      (SchwartzMap.tendsto_smulLeftCLM_comp_smul b.contDiff
        b.hasCompactSupport b.eventuallyEq_one f.val).comp
          tendsto_one_div_add_atTop_nhds_zero_nat
    refine measurable_of_tendsto_metrizable (f := fun n (ω : Field 2) => ω (F n))
      (fun n => ?_) (tendsto_pi_nhds.mpr fun ω => (ω.continuous.tendsto _).comp ht)
    have hb : HasCompactSupport (fun x => b (e n • x)) :=
      b.hasCompactSupport.comp_smul (by unfold e; positivity)
    have he := SchwartzMap.smulLeftCLM_apply
      (hb.hasTemperateGrowth (b.contDiff.comp (contDiff_const_smul (e n)))) f.val
    have hc : HasCompactSupport ⇑(F n) := by
      unfold F
      rw [he]
      exact hb.smul_right
    have hh (x : Point 2) (hx : x ∉ U) : F n x = 0 := by
      unfold F
      rw [he]
      simp [f.property x hx]
    exact (measurable_pi_apply (⟨F n,hc,hh⟩ : Compact U)).comp (comap_measurable (read U))
  let _ : MeasurableSpace (Field 2) := information U
  apply Measurable.comap_le
  exact Measurable.of_eval fun f => evaluate f.property.2

theorem factor {U : Set (Point 2)} {X : Field 2 → ℝ} (hX : Measurable[information U] X) :
    ∃ f : (Compact U → ℝ) → ℝ, Measurable f ∧ X = f ∘ read U := by
  rw [compact_information U] at hX
  exact hX.exists_eq_measurable_comp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball
end
