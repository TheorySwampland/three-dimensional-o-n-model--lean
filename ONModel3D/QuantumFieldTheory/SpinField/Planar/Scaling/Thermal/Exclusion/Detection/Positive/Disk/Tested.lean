module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Test

/-! Nonnegative continuous weights bounded by one on the entry
interval suffice for all collar tests. -/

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

namespace Split.Column

variable {ι : Type*} {J : Type} {l : Filter ι} {d : ι → ℕ} {S : ∀ i, Mask (d i)}
  {hd : ∀ i, 1 ≤ d i} {Y : ∀ i, Operator (S i)} {u : ∀ i, Column (S i)}
  {c : ∀ i, Cells (S i) J}

def Calibrated (l : Filter ι) (hd : ∀ i, 1 ≤ d i) (u : ∀ i, Column (S i))
    (c : ∀ i, Cells (S i) J) (Y : ∀ i, Operator (S i)) : Prop :=
  ∀ a : J × J, ∀ f : ℝ → ℝ, ∀ hf : Continuous f, (∀ t, 0 ≤ f t) →
    ∀ hb : ∀ t, |t| ≤ 1 → ‖f t‖ ≤ 1,
    ∃ r ≥ (0 : ℝ), Tendsto (fun i => (u i).pair (c i) (Y i) a f (hd i) hf hb) l (𝓝 r)

theorem tested (ht : Calibrated l hd u c Y) :
    Collar.Tested l (fun i => expand (c i)) (fun i => enlarge (Y i))
      (fun i => rim (S i) (hd i) ((u i).reference (hd i))) := by
  intro a f hf hp
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Set.Icc (-1:ℝ) 1))
  let M := max 1 B
  have hm : 0 < M := lt_max_of_lt_left zero_lt_one
  let g (t : ℝ) := M⁻¹ * f t
  have hg : Continuous g := continuous_const.mul hf
  have hb (t : ℝ) (ht : |t| ≤ 1) : ‖g t‖ ≤ 1 := by
    unfold g
    rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hm.le),
      inv_mul_le_iff₀ hm,mul_one]
    exact (hB t (abs_le.mp ht)).trans (le_max_right ..)
  obtain ⟨r,hr,he⟩ := ht a g hg (fun t => mul_nonneg (inv_nonneg.mpr hm.le) (hp t)) hb
  refine ⟨M*r,mul_nonneg hm.le hr,(he.const_mul M).congr fun i => ?_⟩
  rw [pair_eq]
  unfold Collar.test
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only [g]
  rw [← mul_assoc,← mul_assoc,← mul_assoc,mul_inv_cancel₀ hm.ne',one_mul]

end Split.Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
