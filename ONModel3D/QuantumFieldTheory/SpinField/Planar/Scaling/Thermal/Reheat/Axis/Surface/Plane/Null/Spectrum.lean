module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Null.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Analytic
public import UniqueCFT.Conformal.Domain.Tube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Vector.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Translation

/-! Continue matrix elements along every causal ray and establish both null spectra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Null

section

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Complex Set
open Length (Band)
open Equator.Loop.Time.Light.Plane (nested_le)
open Equator.Rigid.Special.Axis.Trace (heat_unique)
open Equator.Rigid.Special.Axis.MagneticNet.Null (Triple tube)
open Cone.Physical (shift)
open UniqueCFT.Diamond.Domain (UpperBound)
open scoped Topology InnerProductSpace

variable {U : Ultrafilter ℕ}
    {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {d : ℝ}
    (β : ℕ → Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)

local notation "τ" => time β (nested_le U hW) ht

private theorem real_time {x y : Hilbert β (nested_le U hW) ht}
    {f : Triple → ℂ} (hf : DifferentiableOn ℂ f (tube 1))
    (he : ∀ s > (0:ℝ), ∀ a : ℝ,
      f ((s:ℂ),(a:ℂ),0) = ⟪x,shift β hW ht ((a:ℂ)*I) (τ ((s:ℂ)*I) y)⟫_ℂ)
    (hd : 0 < d) (a b : ℝ) :
    f ((d:ℂ)-I*b,(a:ℂ),0) =
      ⟪x,shift β hW ht ((a:ℂ)*I) (τ b (τ ((d:ℂ)*I) y))⟫_ℂ := by
  let γ (w : ℂ) : Triple := ((d:ℂ)-I*w,a,0)
  let B := shift β hW ht ((a:ℂ)*I)
  let Y := τ ((d:ℂ)*I) y
  have hγ : Differentiable ℂ γ := by unfold γ; fun_prop
  have hsub : MapsTo γ {z : ℂ | 0 ≤ z.im} (tube 1) := by
    intro z hz
    change 0 ≤ z.im at hz
    simp [γ,tube,Complex.mul_re]
    linarith only [hd,hz]
  rw [← ContinuousLinearMap.adjoint_inner_left B]
  refine heat_unique (F := f ∘ γ) (G := fun z => ⟪B.adjoint x, τ z Y⟫_ℂ)
    (hf.comp hγ.differentiableOn (fun z hz => hsub ((show 0 < z.im from hz).le)))
    (time_holomorphic β _ _ _ _)
    (hf.continuousOn.comp hγ.continuous.continuousOn hsub)
    ((innerSL ℂ (B.adjoint x)).continuous.comp_continuousOn
      (time_continuous β _ _ Y)) ?_ b
  intro s hs
  have hw : (d:ℂ)-I*(s*I) = ((s+d:ℝ):ℂ) := by
    rw [mul_comm I, mul_assoc, I_mul_I, mul_neg_one, sub_neg_eq_add, add_comm, ofReal_add]
  change f ((d:ℂ)-I*(s*I),a,0) = ⟪B.adjoint x,τ (s*I) (τ (d*I) y)⟫_ℂ
  rw [hw,he _ (add_pos hs hd),ofReal_add,add_mul,time_add β _ _
    (by simpa using hs.le) (by simpa using hd.le),mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_left]

theorem heated_axis (v : ℝ) (hv : |v| ≤ 1)
    (x y : Hilbert β (nested_le U hW) ht) (hd : 0 < d) :
    ∃ F : ℂ → ℂ, UpperBound F (‖x‖*‖y‖) ∧ ∀ s : ℝ,
      F s = ⟪x, shift β hW ht (((v*(s/2):ℝ):ℂ)*I)
        (τ ((s/2:ℝ):ℂ) (τ ((d:ℂ)*I) y))⟫_ℂ := by
  obtain ⟨f,hf,hb,he⟩ := physical_tube β hW ht x y
  let γ (w : ℂ) : Triple := ((d:ℂ)-I*(w/2), v*(w/2), 0)
  have hγ : Differentiable ℂ γ := by unfold γ; fun_prop
  have hsub : MapsTo γ {z : ℂ | 0 ≤ z.im} (tube 1) := by
    intro z hz
    have ha : 0 ≤ (z/2).im := by
      have he' := congrArg Complex.im (add_halves z)
      rw [Complex.add_im] at he'
      linarith only [show 0 ≤ z.im from hz,he']
    have hle : |v * (z/2).im| ≤ (z/2).im := by
      rw [abs_mul,abs_of_nonneg ha]
      exact mul_le_of_le_one_left ha hv
    simp only [γ,tube,mem_ofPred_eq,mul_im,mul_re,ofReal_im,ofReal_re,zero_mul,
      zero_im,I_im,I_re,sub_re,zero_sub,sub_neg_eq_add,one_mul,add_zero,zero_pow
      (by decide : (2:ℕ) ≠ 0),Real.sqrt_sq_eq_abs]
    exact hle.trans_lt (lt_add_of_pos_left _ hd)
  refine ⟨f ∘ γ,⟨hf.comp hγ.differentiableOn (fun z hz => hsub ((show 0 < z.im from hz).le)),
    hf.continuousOn.comp hγ.continuous.continuousOn hsub,
    fun _ hz => hb _ (hsub hz)⟩,?_⟩
  intro s
  simpa only [Function.comp_apply,γ,ofReal_mul,ofReal_div,ofReal_ofNat] using
    real_time β hW ht (x := x) (y := y) hf he hd (v*(s/2)) (s/2)

end

section

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open Equator.Loop.Time
open Lower.Surface (slice)
open Light.Plane (nested_le)
open Equator.Rigid.Special.Axis.MagneticNet.Null (Spectrum axis_of_scalar scalar_boundary)
open Cone.Physical (translation translation_slice)
open Cone.Ray (time_limit)
open UniqueCFT.Geometry.Wedge (ofSpaceTime)
open UniqueCFT.Diamond.Domain (TubeAxis)

variable (b : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "T" => translation b hW ht
local notation "τ" => time b (nested_le U hW) ht

theorem physical_axis (v : ℝ) (hv : |v| ≤ 1) :
    ∃ A : TubeAxis (Hilbert b (nested_le U hW) ht), ∀ s : ℝ,
      A.act s = (T).op (slice (s/2) (((v*(s/2):ℝ):ℂ)*Complex.I)) := by
  let V (s : ℝ) := (T).op (slice (s/2) (((v*(s/2):ℝ):ℂ)*Complex.I))
  let P (d : ℝ) := τ ((d:ℂ)*Complex.I)
  have hadd (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : 0 < s) : P (r+s) = P r * P s := by
    unfold P
    rw [Complex.ofReal_add,add_mul,time_add b _ _ (by simpa using hr.le) (by simpa using hs.le)]
  refine axis_of_scalar V (fun s => (T).iso _) (scalar_boundary V P hadd
    (time_limit b (nested_le U hW) ht) ?_)
  intro x y d hd
  obtain ⟨f,hf,he⟩ := heated_axis b hW ht v hv x y hd
  refine ⟨f,hf,fun s => ?_⟩
  unfold V
  rw [he,translation_slice]
  rfl

theorem spectrum : Spectrum (translation b hW ht) := by
  constructor
  · obtain ⟨A,hA⟩ := physical_axis b hW ht 1 (by norm_num)
    refine ⟨A,fun s => ?_⟩
    rw [hA]
    congr 1
    simp [slice,ofSpaceTime,Complex.mul_re,Complex.mul_im]
  · obtain ⟨A,hA⟩ := physical_axis b hW ht (-1) (by norm_num)
    refine ⟨A,fun s => ?_⟩
    rw [hA]
    congr 1
    simp [slice,ofSpaceTime,Complex.mul_re,Complex.mul_im]
    ring

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Null
end
