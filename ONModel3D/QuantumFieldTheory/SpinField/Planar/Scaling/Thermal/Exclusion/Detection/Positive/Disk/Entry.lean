module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Stable

/-! Recover a conditional matrix entry by inserting one cell on
each side of the same signed operator. The compression acts by
that scalar on the projected vacuum. -/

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

open Cross.Plane (State)
open InnerProductSpace (rankOne rankOne_apply adjoint_rankOne)
open ContinuousLinearMap (adjoint)

variable {S : Mask h} {J : Type} (u : Column S) (c : Cells S J) (hh : 1 ≤ h)

def insert (j : J) : State →L[ℝ] State := actual hh (u.place c j)

theorem insert_reference (j : J) :
    u.insert c hh j (u.reference hh) = u.insert c hh j origin := by
  apply (rim S hh).injective
  apply Lp.ext
  filter_upwards [actual_ae hh (u.place c j) (u.reference hh),u.reference_ae hh,
    u.place_ae c j hh] with p ht hp he
  rw [insert,ht,hp,he]
  change rankOne ℝ ((c.bin p.2).cell j) (u.wave p.2)
    (u.amplitude hh p • u.wave p.2) = _
  rw [rankOne_apply,real_inner_smul_right,real_inner_self_eq_norm_sq,u.unit,one_pow,mul_one]

theorem adjoint_insert (j : J) (x : State) :
    ∀ᵐ p ∂law S, rim S hh (adjoint (u.insert c hh j) x) p =
      ⟪(c.bin p.2).cell j,rim S hh x p⟫_ℝ • u.wave p.2 := by
  rw [insert,← actual_dual]
  filter_upwards [actual_ae hh (u.place c j).dual x] with p ht
  rw [ht]
  change adjoint (rankOne ℝ ((c.bin p.2).cell j) (u.wave p.2)) (rim S hh x p) = _
  rw [adjoint_rankOne,rankOne_apply]

variable (Y : Operator S) (a : J × J)

theorem compression :
    Multiple S hh
      (adjoint (u.insert c hh a.1) (actual hh Y (u.insert c hh a.2 (u.reference hh))))
      (u.reference hh) (fun p => entry c Y a p.2) := by
  rw [insert_reference]
  filter_upwards [u.adjoint_insert c hh a.1 (actual hh Y (u.insert c hh a.2 origin)),
    actual_ae hh Y (u.insert c hh a.2 origin),u.place_ae c a.2 hh,u.reference_ae hh]
    with p ht hp he hr
  rw [ht,hp,insert,he,hr,map_smul,real_inner_smul_right,smul_smul,mul_comm]
  rfl

theorem weighted_multiple (f : ℝ → ℝ) (hf : Continuous f)
    (hb : ∀ t, |t| ≤ 1 → ‖f t‖ ≤ 1) :
    Multiple S hh (actual hh (u.weighted c Y a f hf hb) origin)
      (u.insert c hh a.1 (u.reference hh)) (fun p => f (entry c Y a p.2)) := by
  rw [insert_reference,insert]
  filter_upwards [actual_ae hh (u.weighted c Y a f hf hb) origin,
    actual_ae hh (u.place c a.1) origin] with p hp hx
  rw [hp,hx]
  rfl

end Split.Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
