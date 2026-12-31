module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Radial.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Slice.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Heat.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Whole.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact time energy of a radial source. Add one eighth
of the dilation tangent, which has zero expectation. This choice
ensures a second-order zero in the coefficient of the profile
derivative after subtracting the reflected energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Radial

open Critical Filter MeasureTheory Real Set NonGaussian
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future stationary mirror_preserving)
open Mean (Functional)
open Polar (doubled)
open MirrorCap.Shift (dimension tick)
open scoped Topology

variable {d U A K : ℝ} {f : ℝ → ℝ} {F G : Point 2 → ℝ}

theorem eval_add (φ : Functional) (hf : Integrable F) (hg : Integrable G) :
    Mean.eval φ (fun x => F x + G x) = Mean.eval φ F + Mean.eval φ G := by
  change Mean.eval φ (F+G) = _
  rw [Mean.apply φ hf,Mean.apply φ hg,Mean.apply φ (hf.add hg),← map_add]
  rfl

theorem eval_div (φ : Functional) (a : ℝ) (hf : Integrable F) :
    Mean.eval φ (fun x => F x/a) = Mean.eval φ F/a := by
  simp only [div_eq_inv_mul,Mean.smul φ _ hf]

def term (d U : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  slope d U f r/4 + raw d U f r/(2*r) + drift d U f r/8

def density (d U : ℝ) (f : ℝ → ℝ) (x : Point 2) := term d U f (radius x)

structure Finite (d U : ℝ) (f : ℝ → ℝ) : Prop where
  base : Integrable (fun x : Point 2 => raw d U f (radius x))
  first : IntegrableOn (fun r => r*raw d U f r) (Ioi (0:ℝ))
  singular : Integrable (fun x : Point 2 => raw d U f (radius x)/(2*radius x))
  rate : Integrable (fun x : Point 2 => slope d U f (radius x))
  tangent : Integrable (fun x : Point 2 => drift d U f (radius x))
  bound : ∃ K : ℝ, ∀ r, |raw d U f r| ≤ K

theorem Finite.density (h : Finite d U f) : Integrable (density d U f) :=
  ((h.rate.div_const _).add h.singular).add (h.tangent.div_const _)

theorem Regular.finite (h : Regular f) (hd : d ∈ Ioc (3/2:ℝ) 3) (hU : 0 < U) :
    Finite d U f := by
  obtain ⟨K,hK,hk⟩ := h.bound
  have hd' : 1 < d := by linarith only [hd.1]
  have h₀ : 0 ≤ d := by linarith only [hd.1]
  have hb := bounded ⟨h₀,hd.2⟩ hU hk
  have hm := Stress.Geometry.continuous_radius.measurable
  have hg := (h.raw_cont d U).measurable.comp hm
  have hw := Sphere.weight_integrable hd.1
  refine ⟨(hw.const_mul (U*K)).mono' hg.aestronglyMeasurable (.of_forall fun x => (hb _).1),?_,?_,
    (hw.const_mul (3*U*K)).mono' ((h.slope_cont _ _).measurable.comp hm).aestronglyMeasurable
      (.of_forall fun x => (hb _).2.1),
    (hw.const_mul (4*U*K)).mono' ((h.drift_cont _ _).measurable.comp hm).aestronglyMeasurable
      (.of_forall fun x => (hb _).2.2),U*K,fun r => ?_⟩
  · refine ((Slice.first hd').const_mul (U*K)).mono'
      (continuous_id.mul (h.raw_cont _ _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hr',mul_left_comm (U*K)]
    exact mul_le_mul_of_nonneg_left (hb r).1 hr'.le
  · refine ((Slice.singular hd').const_mul (U*K/2)).mono'
      (hg.div (measurable_const.mul hm)).aestronglyMeasurable (.of_forall fun x => ?_)
    have hp : 0 ≤ radius x := sqrt_nonneg _
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (mul_nonneg zero_le_two hp)]
    exact (div_le_div_of_nonneg_right (hb _).1 (mul_nonneg zero_le_two hp)).trans_eq
      (by ring)
  exact (hb _).1.trans (mul_le_of_le_one_right (by positivity)
    (rpow_le_one_of_one_le_of_nonpos (den_one r) (neg_nonpos.mpr h₀)))

theorem Finite.value (h : Finite d U f) (φ : Functional)
    (hz : Mean.eval φ (fun x => drift d U f (radius x)) = 0) :
    Mean.eval φ (Radial.density d U f) =
      Mean.eval φ (fun x => slope d U f (radius x))/4 +
      Mean.eval φ (fun x => raw d U f (radius x)/(2*radius x)) := by
  change Mean.eval φ (fun x => (slope d U f (radius x)/4 + raw d U f (radius x)/(2*radius x)) +
    drift d U f (radius x)/8) = _
  erw [eval_add φ ((h.rate.div_const 4).add h.singular) (h.tangent.div_const 8),
    eval_div φ 8 h.tangent,hz,zero_div,add_zero,eval_add φ (h.rate.div_const 4) h.singular,
    eval_div φ 4 h.rate]

variable {Q : FieldLaw 2} {c Δ : ℝ} {X : Lp ℝ 2 Q.toMeasure} {φ : Functional}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))

include hn in
theorem value (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)
    (hA : 0 < A) (hU : 0 < U) (hf : Regular f)
    (h : Upper (3-Δ) A (radial (3-Δ) U f))
    (hX : DensityReads hu (future.indicator (radial (3-Δ) U f)) X)
    (hφ : Mean.Law hu (doubled (mirror_preserving hν hS hl) X) φ) :
    Generator.Heat hν hS ha hl (vector hu (radial (3-Δ) U f))
      (Mean.eval φ (density (3-Δ) U f)) := by
  have hz := mirror_preserving hν hS hl
  have hd : 3-Δ ∈ Ioc (3/2:ℝ) 3 := ⟨by linarith only [hΔ.2],by linarith only [hΔ.1]⟩
  have hd' : 3-Δ ∈ Icc (0:ℝ) 3 := ⟨by linarith only [hd.1],hd.2⟩
  have hδ := dimension hΔ
  have hx := Density.double hz hδ h (fun x => by rw [← raw_eq,← raw_eq,Sphere.reflection_radius]) hX
  have h₀ := Radial.zero hc hr hz hΔ hA.le hU hf h hx hφ
  have h₁ := hf.finite hd hU
  have h₂ : Slice.Invariant φ := fun _ hε _ _ he =>
    Density.profile_radial hc hδ (hf.smooth _ _) h hx
      (fun _ _ he' => by rw [← raw_eq,← raw_eq]; exact congrArg (raw _ _ _) he') hφ hε he
  obtain ⟨B,hB,h₃⟩ := hf.heat hd' hU h
  obtain ⟨K,hK⟩ := h₁.bound
  rw [h₁.value φ h₀]
  refine Heat.result hν hS ha hl hn hΔ hr hA hB h₃ hX ?_
  refine (Slice.derivative h₂ h₃ hd hB (hf.raw_deriv _ _)
    (fun _ => (raw_eq _ _ _ _).symm) (hf.slope_cont _ _).measurable h₁.rate h₁.base
    h₁.singular h₁.first hK).congr_of_mem (fun s _ => ?_) self_mem_Ici
  exact hφ.displacement hr hδ h hX (fun t => stationary hν hS ha hl (tick t)) s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Radial
end
