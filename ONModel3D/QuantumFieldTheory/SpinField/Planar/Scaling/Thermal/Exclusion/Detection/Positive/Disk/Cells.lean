module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Inside

/-! Nonnegative interior cells have nonnegative coefficients in the
magnetic base column. The corrected operator remains inside the
outer square with its full exterior unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Split

variable {S : Mask h} {J : Type}

abbrev Cells (S : Mask h) (J : Type) := Collar (prior (Rim S)) (Space S) J

def expand (c : Cells S J) : Collar (law S) (Space S) J where
  bin p := c.bin p.2
  measurable := c.measurable.comp_measurePreserving measurePreserving_snd

def Nonnegative (c : Cells S J) : Prop :=
  ∀ᵐ z ∂prior (Rim S), ∀ j, ∀ᵐ x ∂prior (Core S), 0 ≤ (c.bin z).cell j x

theorem base_nonneg (hh : 1 ≤ h) {c : Cells S J} (hc : Nonnegative c)
    (f : Test (Patch h)) (hf : ∀ x, 0 ≤ f x) :
    ∀ᵐ p ∂law S, ∀ j, 0 ≤ ⟪rim S hh ((extension hh).base (lift f)) p,
      ((expand c).bin p).cell j⟫_ℝ := by
  have hm : MeasurePreserving Prod.snd (law S) (prior (Rim S)) := measurePreserving_snd
  filter_upwards [base_ae S hh f,hm.quasiMeasurePreserving.ae hc] with p hp hg
  intro j
  rw [hp,real_inner_smul_left]
  refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (anchor_nonneg h p.1)) ?_
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  have ht : ⇑(lift (slice S f p.2)) =ᵐ[prior (Core S)] slice S f p.2 :=
    ContinuousMap.coeFn_toLp _ _
  filter_upwards [hg j,ht] with x hx he
  rw [Real.inner_apply,he]
  exact mul_nonneg (hf _) hx

theorem corrected_local [Fintype J] (hh : 1 ≤ h) (c : Cells S J) (Y : Operator S) :
    (extension hh).Local (((expand c).corrected (enlarge Y)).pull (rim S hh)) :=
  local_pull hh (c.corrected Y)

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
