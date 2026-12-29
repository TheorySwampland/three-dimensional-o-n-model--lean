module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Growth
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Row
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial
import Mathlib.Tactic.FieldSimp

/-! The magnetic unit in the wall calculation is the actual probe
unit multiplied by the axial normalization. Both comparisons hold
on the same mesh and with constants independent of every subsequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical NonGaussian MeasureTheory Filter
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap Stress.Fixed.Gap.Screen
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Insertion.Radial
open scoped Topology InnerProductSpace Classical

open NonGaussian.Threshold (boxDensity)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ : ℝ} {n : ℕ → ℕ}

variable {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}

theorem integer_eq {r : ℕ} (hr : 0 < r) : mesh r = reciprocal r hr :=
  Subtype.ext (mesh_val hr)

private theorem unit_lower {r : ℕ} {L : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hL : 0 < L)
    (hu : L ≤ (z (mesh r)).val^2 * boxDensity ν r) :
    (Report.unit ν r)⁻¹ ≤ (Real.sqrt L)⁻¹ * Report.scale z r := by
  have hp := Report.unit_pos hν hr
  have hd : 0 < (z (mesh r)).val := (z (mesh r)).property
  have hn : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hc := Real.sqrt_pos.mpr hL
  rw [Report.scale,mesh_val hr,inv_pow,← div_eq_inv_mul,← div_eq_inv_mul,
    le_div_iff₀ hc,inv_mul_le_iff₀ hp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt hL.le,mul_pow,div_pow,
    show (Report.unit ν r)^2 = (r:ℝ)^3 * boxSum ν r from Real.sq_sqrt
      (mul_nonneg (by positivity) (Threshold.boxSum_pos hν r).le)]
  exact hu.trans_eq (by rw [boxDensity]; field_simp)

theorem calibration (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (c : Spacing) :
    let z := Collision.adjust c (probeUnit ν S p)
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ (n : ℕ → ℕ), (∀ j, 0 < n j) → Tendsto n atTop atTop →
      ∀ᶠ j in atTop, (Report.unit ν (n j))⁻¹ ≤ L * Report.scale z (n j) ∧
        (z (mesh (n j))).val^2 * boxSum ν (n j) ≤ U * (n j : ℝ)^3 := by
  obtain ⟨l,u,hl,hu,h⟩ := Rigid.calibration hν hS hp
  intro z
  have hc : 0 < c.val := c.property
  have hv : 0 < c.val^2*l := by positivity
  refine ⟨(Real.sqrt (c.val^2*l))⁻¹,c.val^2*u,by positivity,by positivity,?_⟩
  intro n hn ht
  filter_upwards [h n hn ht] with j he
  have hh : (z (mesh (n j))).val^2 * boxDensity ν (n j) =
      c.val^2 * (Rigid.factor ν S p (n j) (hn j) * boxDensity ν (n j)) := by
    simp only [z,Collision.adjust,integer_eq (hn j),Rigid.factor,mul_pow,mul_assoc]
  have ha := mul_le_mul_of_nonneg_left he.1 (sq_nonneg c.val)
  have hb := mul_le_mul_of_nonneg_left he.2 (sq_nonneg c.val)
  rw [← hh] at ha hb
  refine ⟨unit_lower hν (hn j) hv ha,?_⟩
  rw [boxDensity,← mul_div_assoc,div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (hn j)) _)] at hb
  exact hb

theorem points (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (mesh (n j))) atTop (𝓝 Q))
    (hu : 0 < Rigid.line Q 1) :
    Points ν (Collision.adjust (Rigid.normalizer Q hu) (probeUnit ν S p))
      (Rigid.normalizedKernel Q) n := by
  intro m l y hy τ hτ x hx
  have hm := Magnetic.tendsto hν hS hp (mesh_vanishing.comp (hn.comp hτ)) (hl.comp hτ) l hy hx
  have he := hm.const_mul ((Rigid.normalizer Q hu).val^m)
  refine he.congr fun i => ?_
  simp only [Collision.adjust,mul_pow,mul_assoc,Function.comp_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
