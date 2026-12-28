module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Partition

/-! A square-integrable envelope suffices for uniform vacuum
approximation by the regularized cells. The coefficient bound is
measured under the exterior law. -/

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

namespace Gibbs.Bin

open Split (Mask actual enlarge rim)

variable {S : Mask h} {J : Type} [Fintype J] {δ : ℝ} (b : Bin S J)

def Bounded (w : Split.Field S) (M : ℝ) : Prop :=
  ∃ A : Lp ℝ 2 (Split.law S), ‖A‖ ≤ M ∧
    ∀ᵐ p ∂Split.law S, ∃ g : J → ℝ, (∀ j, ‖g j‖ ≤ ‖A p‖) ∧ w p = b.sum g p.2

def Near (hh : 1 ≤ h) (M ε : ℝ) : Prop :=
  ∃ w : Split.Field S, b.Bounded w M ∧ dist (rim S hh origin) w ≤ ε

variable {b} {M ε : ℝ} {w : Split.Field S} {hh : 1 ≤ h}

theorem Bounded.project (hw : b.Bounded w M) (hd : 0 < δ) :
    dist ((enlarge (b.cells hd).projection).operator w) w ≤
      Fintype.card J * Real.sqrt δ * M := by
  obtain ⟨A,hA,ha⟩ := hw
  rw [dist_eq_norm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hA (by positivity :
    0 ≤ (Fintype.card J:ℝ) * Real.sqrt δ))
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [ha,(enlarge (b.cells hd).projection).operator_ae w,
    Lp.coeFn_sub ((enlarge (b.cells hd).projection).operator w) w] with p hp ht he
  obtain ⟨g,hg,hv⟩ := hp
  rw [he,Pi.sub_apply,← dist_eq_norm,ht,hv,mul_right_comm]
  exact regularized_sum (b.piece p.2) (b.orthogonal p.2) hd g hg

theorem Near.estimate (hn : b.Near hh M ε) (hd : 0 < δ) :
    dist (actual hh (b.cells hd).projection origin) origin ≤
      2 * ε + Fintype.card J * Real.sqrt δ * M := by
  obtain ⟨w,hw,he⟩ := hn
  let P := (enlarge (b.cells hd).projection).operator
  let v := rim S hh origin
  have hp : dist (P v) (P w) ≤ dist v w := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact (P.le_of_opNorm_le (enlarge (b.cells hd).projection).norm_operator _).trans_eq
      (one_mul _)
  rw [← (rim S hh).dist_map,actual,← Split.intertwine]
  change dist (P v) v ≤ _
  change dist v w ≤ ε at he
  have hc : dist (P w) w ≤ Fintype.card J * Real.sqrt δ * M := hw.project hd
  linarith only [he,hp,hc,dist_triangle (P v) (P w) v,
    dist_triangle (P w) w v,dist_comm v w]

end Gibbs.Bin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
