module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Primitive

/-! Sum reflected dyadic increments with an explicit tail uniformly above a positive height. -/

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

private theorem axis (x : Point 2) :
    x - timeFlip *ᵥ x = Pi.single 0 (2*x 0) := by
  rw [timeFlip_point]
  funext i
  fin_cases i <;> simp [Collision.Mirror.point_apply]
  ring

private theorem sign_abs (i : Fin 3) : |timeSign i| = 1 := by
  unfold timeSign
  split <;> simp

include A R in
theorem increment :
    ∀ᶠ j in atTop, ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 → 8 * fraction j ^ (A.δ/4) ≤ ρ →
      ∀ {x : Point 2}, ρ ≤ x 0 → ∀ i t, dist (wave J d j x i t) (wave J d (j+1) x i t) ≤
        Series.price A.B A.δ ρ j := by
  filter_upwards [A.estimate,A.room] with j hj hroom ρ hρ hu hs x hx i t
  have hsmall : fraction j ^ (A.δ/4) ≤ ρ :=
    (le_mul_of_one_le_left (Real.rpow_nonneg (fraction_pos _).le _) (by norm_num : (1:ℝ) ≤ 8)).trans hs
  have h₁ := hroom.1.trans hsmall
  have h₂ := hroom.2.trans hsmall
  let s := x 0 - ρ
  let z := x - Pi.single 0 s
  have hs' : 0 ≤ s := sub_nonneg.mpr hx
  have hz : z 0 = ρ := by simp [z,s]
  have hx' : spatial 0 + (Pi.single 0 s + z) = x := by
    have h : spatial 0 = 0 := by funext i; fin_cases i <;> simp [spatial]
    rw [h,zero_add,show z = x - Pi.single 0 s from rfl,add_sub_cancel]
  rw [dist_comm,dist_eq_norm,← hx',moves A R (h₂.trans_eq hz.symm) hs',
    moves A R (h₁.trans_eq hz.symm) hs',← map_sub,← map_sub,R.shifts.norm_le]
  refine (cool_bound R.wick.clock hs' _).trans ?_
  have hm : complexify Q (Series.diff d Q j z i t) ∈ Recovery.Plane.futureSpace Q := by
    rw [Series.diff,map_sub]
    exact Submodule.sub_mem _ (A.future (h₂.trans_eq hz.symm) i t)
      (A.future (h₁.trans_eq hz.symm) i t)
  have hc : Covariant Q (Series.diff d Q j) :=
    (A.covariant (j+1)).sub (A.covariant j)
  have he : value J (Series.diff d Q j z i t) = wave J d (j+1) z i t - wave J d j z i t := by
    simp only [wave,value,Series.diff,map_sub]
  rw [← he]
  refine le_of_sq_le_sq ?_ (Series.price_nonneg A.size _ _ _)
  rw [← abs_of_nonneg (sq_nonneg ‖value J (Series.diff d Q j z i t)‖),value_sq R hm,hc.flip,real_inner_smul_left,
    hc.pair hc,axis,hz,abs_mul,abs_mul (timeSign i),sign_abs,sign_abs,one_mul,one_mul]
  exact hj hρ hu hs i t

def stress (J : Lp ℂ 2 Q.toMeasure →L[ℂ] E) (d : Design) (x : Point 2) (i t : Fin 3) :=
  limUnder atTop (fun j => wave J d j x i t)

def ratio (A : Cost S Q d) := ((2:ℝ)⁻¹) ^ (A.δ/4)

theorem ratio_lt : ratio A < 1 := by
  have h := Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num : (2:ℝ)⁻¹ < 1) (show 0 < A.δ/4 by linarith only [A.rate])
  simpa only [ratio,Real.one_rpow] using h

theorem ratio_power (j : ℕ) : ratio A ^ j = fraction j ^ (A.δ/4) := by
  have hbase : 0 ≤ (2:ℝ)⁻¹ := by norm_num
  unfold ratio fraction
  rw [← inv_pow,← Real.rpow_mul_natCast hbase,← Real.rpow_natCast_mul hbase,
    mul_comm (A.δ/4) (j:ℝ)]

theorem eventually_small {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ j in atTop, 8 * fraction j ^ (A.δ/4) ≤ ρ := by
  have hpos : 0 < A.δ/4 := by linarith only [A.rate]
  have h := (fraction_bound.tendsto_zero.rpow_const (Or.inr hpos.le)).const_mul 8
  rw [Real.zero_rpow hpos.ne',mul_zero] at h
  exact h.eventually_le_const hρ

include A R

theorem tail :
    ∀ᶠ j in atTop, ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 → 8 * fraction j ^ (A.δ/4) ≤ ρ →
      ∀ {x : Point 2}, ρ ≤ x 0 → ∀ i t,
        Tendsto (fun n => wave J d n x i t) atTop (𝓝 (stress J d x i t)) ∧
        ‖wave J d j x i t - stress J d x i t‖ ≤ Series.price A.B A.δ ρ j / (1 - ratio A) := by
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp (increment A R)
  filter_upwards [eventually_ge_atTop j₀] with j hj ρ hρ hu hs x hx i t
  let u (n : ℕ) := wave J d (j+n) x i t
  let L := Series.price A.B A.δ ρ j
  have hd (n : ℕ) : dist (u n) (u (n+1)) ≤ L * ratio A ^ n := by
    have ht : fraction (j+n) ^ (A.δ/4) = fraction j ^ (A.δ/4) * ratio A ^ n := by
      rw [← ratio_power A,← ratio_power A,pow_add]
    have hs' : 8 * fraction (j+n) ^ (A.δ/4) ≤ ρ := by
      rw [ht,← mul_assoc]
      have hnn : 0 ≤ ratio A := Real.rpow_nonneg (by norm_num) _
      exact (mul_le_of_le_one_right (by have := fraction_pos j; positivity)
        (pow_le_one₀ hnn (ratio_lt A).le)).trans hs
    refine (hj₀ (j+n) (hj.trans (Nat.le_add_right _ _)) hρ hu hs' hx i t).trans_eq ?_
    rw [Series.price,ht,show L = Series.price A.B A.δ ρ j from rfl,Series.price]
    ring

  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (ratio A) L (ratio_lt A) hd)
  have hv' : Tendsto (fun n => wave J d n x i t) atTop (𝓝 v) := by
    refine (tendsto_add_atTop_iff_nat j).mp (hv.congr fun n => ?_)
    simp only [u,Nat.add_comm n j]
  rw [stress,hv'.limUnder_eq]
  refine ⟨hv',?_⟩
  rw [← dist_eq_norm]
  exact dist_le_of_le_geometric_of_tendsto₀ (ratio A) L (ratio_lt A) hd hv

theorem stress_limit {x : Point 2} (hx : 0 < x 0) (i t : Fin 3) :
    Tendsto (fun n => wave J d n x i t) atTop (𝓝 (stress J d x i t)) := by
  have hp := lt_min one_pos hx
  obtain ⟨j,hj,hs⟩ := ((tail A R).and (eventually_small A hp)).exists
  exact (hj hp (min_le_left _ _) hs (min_le_right _ _) i t).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave
end
