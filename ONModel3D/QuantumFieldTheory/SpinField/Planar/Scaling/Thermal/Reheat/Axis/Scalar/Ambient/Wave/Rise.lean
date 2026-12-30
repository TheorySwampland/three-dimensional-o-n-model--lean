module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Limit

/-! Approach the zero plane along a dyadic schedule with vanishing lift cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave

open Critical Filter MeasureTheory QFTInfra.Foundation
open Root.Gaussian (Design)
open Root.Gaussian.Design (fraction fraction_pos fraction_le fraction_succ fraction_bound)
open Entry (block scale count_one)
open Stress.Shear.Net (Space)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Divergence
open Equator.Rigid.Special.Axis.Divergence.Field
  (Covariant point spatial point_move future_of_local complexify_inner complexify_mirror timeFlip
    timeFlip_point timeSign)
open Equator.Rigid.Special.Axis.Divergence.Slice (complexify complexify_ae complexify_norm)
open Equator.Rigid.Special.Axis.Divergence.Local (cool cool_bound)
open Equator.Rigid.Special.Axis.Divergence.Radial (Plane Shifts)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Carrier (Realizes mirror_preserving)
open Surface.Lift (Cut)
open scoped Topology InnerProductSpace Matrix

variable {S : LatticeFamily} {Q : FieldLaw 2} {d : Design}

variable {M : MomentFamily 2} {hm : RepresentsMoments Q M} {T : Probe.Traces hm}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {B : Cut → E →L[ℂ] E} {Ω : E}
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] E} {V : Plane → E →L[ℂ] E}
    {hS : IsRawField S} {hQ : Q ∈ family S}
    (A : Cost S Q d) (R : Realizes hS hQ T C Ω B J V)

def rise (A : Cost S Q d) (j : ℕ) := fraction j ^ (A.δ / 32)

theorem rise_pos (j : ℕ) : 0 < rise A j := Real.rpow_pos_of_pos (fraction_pos _) _

theorem rise_le (j : ℕ) : rise A j ≤ 1 :=
  Real.rpow_le_one (fraction_pos _).le (fraction_le _) (div_nonneg A.rate.le (by norm_num))

theorem rise_power (j : ℕ) : fraction j ^ (A.δ / 4) = rise A j ^ 8 := by
  rw [rise,← Real.rpow_mul_natCast (fraction_pos _).le]
  congr 1
  push_cast
  ring

theorem rise_limit : Tendsto (rise A) atTop (𝓝[>] 0) := by
  have hp : 0 < A.δ/32 := div_pos A.rate (by norm_num)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall (rise_pos A)⟩
  have ht := fraction_bound.tendsto_zero.rpow_const (Or.inr hp.le)
  rwa [Real.zero_rpow hp.ne'] at ht

theorem inside : ∀ᶠ j in atTop, 8 * fraction j ^ (A.δ/4) ≤ rise A j := by
  have ht := (((rise_limit A).mono_right nhdsWithin_le_nhds).pow 7).const_mul 8
  rw [zero_pow (by decide),mul_zero] at ht
  filter_upwards [ht.eventually_le_const one_pos] with j hj
  rw [rise_power A,pow_succ,← mul_assoc]
  exact mul_le_of_le_one_left (rise_pos A j).le hj

theorem radius_rise : ∀ᶠ j in atTop, radius d j ≤ rise A j := by
  filter_upwards [inside A,A.room] with j h₁ h₂
  have h := rise_pos A j
  linarith only [h₁,h₂.1,h]

def price (A : Cost S Q d) (j : ℕ) := Series.price A.B A.δ (rise A j) j / (1 - ratio A)

theorem price_limit : Tendsto (price A) atTop (𝓝 0) := by
  have ht := ((((rise_limit A).mono_right nhdsWithin_le_nhds).pow 4).const_mul
    ((2:ℝ)^4 * (A.B+1))).div_const (1-ratio A)
  rw [zero_pow (by decide),mul_zero,zero_div] at ht
  refine ht.congr fun j => ?_
  have hj := (rise_pos A j).ne'
  rw [price,Series.price,rise_power]
  congr 1
  field_simp

include R

theorem cost_limit :
    ∀ᶠ j in atTop, ∀ i t,
      ‖wave J d j (Pi.single 0 (rise A j)) i t - stress J d (Pi.single 0 (rise A j)) i t‖ ≤ price A j := by
  filter_upwards [tail A R,inside A] with j hj h i t
  exact (hj (rise_pos A j) (rise_le A j) h (x := Pi.single 0 (rise A j)) (by rw [Pi.single_eq_same]) i t).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave
end
