module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Heat.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Estimate
import Mathlib.Tactic.Linarith

/-! A fixed positive heat interval makes the clipped plane multipliers
Cauchy in operator norm, with a rate uniform over all cutoffs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Collision Filter MeasureTheory NonGaussian Margin
open Critical.Rotation (Plane)
open Recovery.Plane
open Recovery.Plane.Embedding (translation pull)
open Equator.Loop.Time
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Transfer (trimDifference trimDifference_multiplier continuous_clipDifference
  abs_clipDifference_le abs_clipDifference_le_sq)
open scoped ContDiff Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)


variable {M : MomentFamily 2} {X : Field 2 → ℝ} {Y : space Q}
    {ψ : Plane → ℝ} {q s c d : ℝ} {i : Fin (2 : ℕ+)}

local notation "T" => fun s : ℝ => translation hν hS ha hl (Pi.single 0 s)

theorem heat_norm (s : ℝ) : ‖T s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  let U := Embedding.pull (stationary hν hS ha hl (Pi.single 0 s))
  exact ((planeSpace Q).norm_orthogonalProjectionOnto_apply_le (U x.val)).trans_eq
    (U.norm_map _)

theorem trim_norm (Q : FieldLaw 2) (hX : Measurable[zeroRecord] X) (hc : 0 < c) :
    ‖(trim Q hX hc).multiplier‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc.le
  intro x
  refine le_trans (b := ‖(c:ℂ) • x‖) ?_ (le_of_eq ?_)
  case refine_2 => rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc.le]
  change ‖((trim Q hX hc).multiplier x).val‖ ≤ ‖(c:ℂ) • x.val‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(trim Q hX hc).multiplier_apply x,Lp.coeFn_smul (c:ℂ) x.val] with w hw hs
  rw [hw,hs,Pi.smul_apply,smul_eq_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc]
  exact mul_le_mul_of_nonneg_right (NonGaussian.Charge.Truncation.abs_clip hc.le _) (norm_nonneg _)

variable (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M)
    (hq : 1 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hf : ∀ x, 0 ≤ ψ x)
    (hY : Tendsto (fun n => Color.fieldLeg hm i (slabTest n hψ hc)) atTop (𝓝 Y.val))
    (hX : Measurable[zeroRecord] X) (hx : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ))

include r hn hu hv ht he hp hQ hq h₂ hy hd hf hY hx

theorem trim_gap (hs : 0 < s) (h₁ : 0 < c) (h₀ : 0 < d) :
    ‖T s * (trim Q hX h₁).multiplier * T s - T s * (trim Q hX h₀).multiplier * T s‖ ≤
      (c⁻¹+d⁻¹) * rate Q ψ q s := by
  have hR := rate_nonneg hν hS hp hQ hy hf hs q
  have hL : 0 ≤ c⁻¹+d⁻¹ := by positivity
  have hg := Transfer.plane_sandwich_norm r hν hS ha hl hn hu hv ht he hs
    (mul_nonneg hL hR) (trimDifference Q hX h₁ h₀)
  have hw := absolute_moments hν hS ha hl hp hQ hy hf hs hm hq h₂ hd hψ hc hY hx
    (continuous_clipDifference c d) (abs_clipDifference_le h₁.le h₀.le) hL
    (abs_clipDifference_le_sq h₁ h₀)
  have hz := hg hw
  rw [trimDifference_multiplier] at hz
  refine le_trans (le_of_eq ?_) hz
  apply congrArg norm
  ext x : 1
  exact (map_sub (T s) _ _).symm

theorem trim_bound (hs : 0 < s) (h₁ : 0 < c) (hc' : 1 ≤ c) :
    ‖T s * (trim Q hX h₁).multiplier * T s‖ ≤ 1+2*rate Q ψ q s := by
  let B := (trim Q hX one_pos).multiplier
  have ht' := heat_norm hν hS ha hl s
  have hB : ‖B‖ ≤ 1 := trim_norm Q hX one_pos
  have h₀ : ‖T s * B * T s‖ ≤ 1 := by
    refine ((T s * B).opNorm_comp_le (T s)).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) ht').trans ?_
    exact ((T s).opNorm_comp_le B).trans ((mul_le_of_le_one_right (norm_nonneg _) hB).trans ht')
  have hgap := trim_gap r hν hS ha hl hn hu hv ht he hp hQ hm hq h₂ hy hd hψ hc hf hY hX hx
    hs h₁ one_pos
  have hR := rate_nonneg hν hS hp hQ hy hf hs q
  have hw : c⁻¹+(1:ℝ)⁻¹ ≤ 2 := by
    rw [inv_one]
    linarith only [inv_le_one_of_one_le₀ hc']
  rw [add_comm (1:ℝ)]
  exact (norm_le_norm_sub_add _ (T s * B * T s)).trans
    (add_le_add (hgap.trans (mul_le_mul_of_nonneg_right hw hR)) h₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
