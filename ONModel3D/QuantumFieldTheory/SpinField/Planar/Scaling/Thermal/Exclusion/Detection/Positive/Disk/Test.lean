module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Column

/-! Physical matrix elements of a local weighted cell and an ordinary
cell compute the collar tests in the projected vacuum. -/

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

variable {S : Mask h} {J : Type} (u : Column S) (c : Cells S J) (Y : Operator S)

def entry (a : J × J) (z : Outer S) := (c.bin z).entry (Y.op z) a.1 a.2

theorem entry_le (a : J × J) (z : Outer S) : |entry c Y a z| ≤ 1 := by
  refine (abs_real_inner_le_norm ..).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) ((c.bin z).bound _)).trans
    ((Y.short z _).trans ((c.bin z).bound _))

theorem entry_measurable (a : J × J) :
    AEStronglyMeasurable (entry c Y a) (prior (Rim S)) := by
  have ht : Continuous (fun z : (J → Space S) × (Space S →L[ℝ] Space S) =>
      ⟪z.1 a.1,z.2 (z.1 a.2)⟫_ℝ) := by fun_prop
  exact ht.comp_aestronglyMeasurable (c.measurable.prodMk Y.measurable)

variable (a : J × J) (f : ℝ → ℝ) (hf : Continuous f) (hb : ∀ t, |t| ≤ 1 → ‖f t‖ ≤ 1)

def weighted (hf : Continuous f) (hb : ∀ t, |t| ≤ 1 → ‖f t‖ ≤ 1) : Operator S where
  op z := f (entry c Y a z) • (u.place c a.1).op z
  measurable := (hf.comp_aestronglyMeasurable (entry_measurable c Y a)).smul
    (u.place c a.1).measurable
  bound z := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb _ (entry_le c Y a z))).trans
      ((u.place c a.1).bound z)

def pair (hh : 1 ≤ h) (hf : Continuous f) (hb : ∀ t, |t| ≤ 1 → ‖f t‖ ≤ 1) :=
  ⟪actual hh (u.weighted c Y a f hf hb) origin,
    actual hh Y (actual hh (u.place c a.2) origin)⟫_ℝ

theorem pair_eq (hh : 1 ≤ h) :
    u.pair c Y a f hh hf hb =
      (expand c).test (enlarge Y) a f (rim S hh (u.reference hh)) := by
  rw [pair,← (rim S hh).inner_map_map,L2.inner_def,Collar.test]
  refine integral_congr_ae ?_
  filter_upwards [actual_ae hh (u.weighted c Y a f hf hb) origin,
    actual_ae hh Y (actual hh (u.place c a.2) origin),u.place_ae c a.2 hh,
    u.square hh] with p hp hq hr hs
  rw [hp,hq,hr,hs]
  change ⟪f (entry c Y a p.2) • (u.amplitude hh p • (c.bin p.2).cell a.1),
      Y.op p.2 (u.amplitude hh p • (c.bin p.2).cell a.2)⟫_ℝ =
    f (entry c Y a p.2) * entry c Y a p.2 * u.amplitude hh p ^ 2
  rw [map_smul,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right]
  unfold entry Partition.entry
  ring

end Split.Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
