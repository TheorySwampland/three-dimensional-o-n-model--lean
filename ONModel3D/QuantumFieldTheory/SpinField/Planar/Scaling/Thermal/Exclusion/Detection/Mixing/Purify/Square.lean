module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Commute

/-! A projection estimate on the exterior of a true lattice square
yields one square operator whose action on the vacuum approximates the
given plane vector. Its norm is bounded by the mass of that vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter
open ContinuousLinearMap (adjoint)
open scoped Classical InnerProductSpace Topology
open Detection.Positive (Extension ProductState)
open Positive.Cross.Plane (State embed heat)
open Positive.Disk (extension origin project0)
open Positive.Disk.Split (Outside)
open Positive.Square (Map)

variable {h p r : ℕ} {hh : 1 ≤ h} {x : State} {δ ε : ℝ}

theorem scale_act {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : Extension G H) (T : G →L[ℝ] G) (c : ℝ) :
    B.act (c • T) = c • B.act T := by
  refine ContinuousLinearMap.ext fun z =>
    closure_minimal ?_ (isClosed_eq (B.act (c • T)).continuous (c • B.act T).continuous) (B.total z)
  rintro _ ⟨n,W,v,hw,rfl⟩
  change B.act (c • T) (∑ j, W j (v j)) = (c • B.act T) (∑ j, W j (v j))
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hw i,smul_apply,smul_apply,map_smul,hw i]

private theorem both {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →L[ℝ] H) (a : ℝ) (z : H) :
    ⟪P (a • z),a • z⟫_ℝ = a^2 * ⟪P z,z⟫_ℝ := by
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq]

/-- The exterior comparison on the actual lattice plane. -/
def OutsideBound (hh : 1 ≤ h) (x : State) (δ : ℝ) : Prop :=
  ∀ P : State →L[ℝ] State, IsStarProjection P → ‖P‖ ≤ 1 → Outside hh P →
    ⟪P x,x⟫_ℝ ≤ ‖x‖^2 * ⟪P origin,origin⟫_ℝ + δ

theorem OutsideBound.localize (hc : OutsideBound hh x δ) (he : 0 < ε) (hd : δ < ε^2) :
    ∃ T : Map h, ‖T‖ ≤ ‖x‖ ∧ ‖x - (extension hh).act T origin‖ < ε := by
  let B := extension hh
  have ha : Comparison (localAlgebra B) (‖x‖ • origin) x δ := by
    intro P hp hn hc'
    have hy : Outside hh P := fun T v => DFunLike.congr_fun (hc' _ (B.local_act T)).eq v
    rw [both]
    exact hc _ hp hn hy
  obtain ⟨U,hu,hv⟩ := compress B ha he hd
  refine ⟨‖x‖ • U,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) hu
  rw [scale_act,smul_apply]
  rwa [map_smul] at hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
