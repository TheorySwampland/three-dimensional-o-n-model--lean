module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Heat.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Norm
import Mathlib.Tactic.Linarith

/-! One inverse-square estimate works for all heated letters in a
fixed word, without any lower bound on their positive cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical MeasureTheory
open Equator.Rigid.Special.Axis
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero moveEquiv)
open scoped InnerProductSpace ComplexConjugate

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Probe.Traces hm} {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}

open Equator.Rigid (line)
open Equator.Rigid.Special.Axis.Transfer (planePair)

private theorem short {s D P X F : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hX : X ≤ F * s^(-(2:ℝ))) :
    1 + 2 * (D + P * X) ≤ (1 + 2 * (D + P * F)) * s^(-(2:ℝ)) := by
  have h₁ : 1 ≤ s^(-(2:ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs' (by norm_num)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₁ hD,mul_le_mul_of_nonneg_left hX hP]

variable {S : LatticeFamily} {η c A : ℝ}
    (hS : IsRawField S) (hg : Growth η c A) (hη : 0 < η) (hc : 0 < c)
    (hA : 0 < A) (hQ : Q ∈ family S) (hline : Strict (line Q) η)
variable (h : Wick T C Ω B) (hd : cyclic C Ω B = ⊤)

include hS hg hη hc hA hQ hline h hd

theorem Wick.controlled {k : ℕ} (b : Fin k → Probe.Letter) {z : ℕ → Fin k → ℝ}
    (hz : ∀ n i, 0 < z n i) :
    ∃ F, Probe.Controlled C (fun n i => B (cut (b i) (hz n i))) F := by
  let D (i) := planePair Q (b i).plane (b i).plane 0
  let P (i) := (∫ x, (b i).plane x)^2
  obtain ⟨L,hL,hb⟩ := tail_bound hS hg hη hc hA hQ hline
  let F (i) := 1 + 2 * (D i + P i * L)
  have hD (i) : 0 ≤ D i := planePair_nonneg hS hg hη hc hA hQ (b i).plane_nonneg _
  have hP (i) : 0 ≤ P i := sq_nonneg _
  have hF (i) : 0 ≤ F i :=
    add_nonneg zero_le_one (mul_nonneg zero_le_two (add_nonneg (hD i) (mul_nonneg (hP i) hL)))
  refine ⟨∑ i, F i,Finset.sum_nonneg (fun i _ => hF i),fun n i s hs hs' => ?_⟩
  have hR := rate_nonneg hS hg hη hc hA hQ hline (b i).plane_nonneg hs
  have hnorm := Wick.sandwich hS hQ h hd (cut (b i) (hz n i)) hs hR
    (middle_square hS hg hη hc hA hQ hline T (cut (b i) (hz n i)) hs)
  have hl : F i ≤ ∑ j, F j :=
    Finset.single_le_sum (f := F) (fun j _ => hF j) (Finset.mem_univ i)
  exact hnorm.trans ((short hs hs' (hD i) (hP i) (hb s hs hs')).trans
    (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hs.le _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
