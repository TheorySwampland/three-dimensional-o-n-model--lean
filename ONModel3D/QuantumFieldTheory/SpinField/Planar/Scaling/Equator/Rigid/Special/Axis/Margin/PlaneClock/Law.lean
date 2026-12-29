module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneClock
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneClock
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Borchers.Time

/-! Semigroup and shift identities for the inherited complex time evolution. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Filter MeasureTheory NonGaussian
open Equator.Loop.Time
open Recovery.Plane (Realization space vacuum)
open Recovery.Plane.Embedding (j j_vacuum translation)
open Recovery.Strong.Mesh (field)
open scoped ComplexConjugate ComplexInnerProductSpace Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {Z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => field S Z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S Z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "J" => j r hν hS ha hl hn hu hv ht he
local notation "T" => Light.Plane.time hν hv (ht.mono_left hu)
local notation "C" => clock r hν hS ha hl hn hu hv ht he
local notation "H" => fun s : ℝ => translation hν hS ha hl (Pi.single 0 s)

theorem clock_zero : C 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply (J).injective
  simpa only [Light.Plane.time_zero,one_apply_eq_self] using
    clock_intertwines r hν hS ha hl hn hu hv ht he (w := 0) (by simp) x

theorem clock_add {w v : ℂ} (hw : 0 ≤ w.im) (hv' : 0 ≤ v.im) :
    C (w+v) = C w * C v := by
  apply ContinuousLinearMap.ext
  intro x
  apply (J).injective
  rw [mul_apply_eq_comp,
    clock_intertwines r hν hS ha hl hn hu hv ht he (show 0 ≤ (w+v).im from add_nonneg hw hv'),
    clock_intertwines r hν hS ha hl hn hu hv ht he hw,
    clock_intertwines r hν hS ha hl hn hu hv ht he hv',
    Light.Plane.time_add hν hv (ht.mono_left hu) hw hv',mul_apply_eq_comp]

theorem clock_star {w : ℂ} (hw : 0 ≤ w.im) : C (-conj w) = star (C w) := by
  rw [clock,clock,Light.Plane.time_star hν hv (ht.mono_left hu) hw,Light.Recover.pullback_star]

theorem clock_vacuum {w : ℂ} (hw : 0 ≤ w.im) : C w (vacuum Q) = vacuum Q := by
  apply (J).injective
  rw [clock_intertwines r hν hS ha hl hn hu hv ht he hw,j_vacuum,
    Light.Plane.time_origin hν hv (ht.mono_left hu) hw]

theorem clock_norm {w : ℂ} (hw : 0 ≤ w.im) : ‖C w‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [← (J).norm_map (C w x),clock_intertwines r hν hS ha hl hn hu hv ht he hw,
    ← (J).norm_map x]
  exact (T w).le_of_opNorm_le (Light.Plane.time_norm hν hv (ht.mono_left hu) hw) _

theorem clock_real_inv (u : ℝ) : C (u : ℂ) * C (-(u : ℂ)) = 1 := by
  rw [← clock_add r hν hS ha hl hn hu hv ht he (w := (u : ℂ)) (v := -(u : ℂ))
    (by simp) (by simp),add_neg_cancel,clock_zero]

theorem clock_continuous (x : space Q) : ContinuousOn (fun w => C w x) {w : ℂ | 0 ≤ w.im} :=
  (J).toContinuousLinearMap.adjoint.continuous.comp_continuousOn
    (Light.Plane.time_continuous hν hv (ht.mono_left hu) (J x))

theorem clock_holomorphic (x : space Q) : DifferentiableOn ℂ (fun w => C w x) {w : ℂ | 0 < w.im} :=
  (J).toContinuousLinearMap.adjoint.differentiable.comp_differentiableOn
    ((Lower.Surface.clockAxis hν hv (ht.mono_left hu)).upper (J x)).1

/-- Adding a positive imaginary gap to a complex time acts by the ordinary heat translation. -/
theorem clock_heat_add {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : 0 ≤ w.im) :
    C (w + (s : ℂ) * Complex.I) = C w * H s := by
  rw [clock_add r hν hS ha hl hn hu hv ht he hw (by simpa using hs.le),clock_heat r hν hS ha hl hn hu hv ht he hs]

theorem clock_heat_commute {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : 0 ≤ w.im) :
    Commute (C w) (H s) := by
  rw [Commute,SemiconjBy,← clock_heat_add r hν hS ha hl hn hu hv ht he hs hw,add_comm,
    clock_add r hν hS ha hl hn hu hv ht he (by simpa using hs.le) hw,
    clock_heat r hν hS ha hl hn hu hv ht he hs]

/-- Real time shifts pass through the two positive heat gaps around a bounded insertion. -/
theorem clock_heat_sandwich {s v : ℝ} (hs : 0 < s) (hv' : 0 < v) (u : ℝ)
    (B : space Q →L[ℂ] space Q) :
    H s * (C (u : ℂ) * B * C (-(u : ℂ))) * H v =
      C ((u : ℂ) + (s : ℂ) * Complex.I) * B * C (-(u : ℂ) + (v : ℂ) * Complex.I) := by
  rw [clock_heat_add r hν hS ha hl hn hu hv ht he hs (w := (u : ℂ)) (by simp),
    clock_heat_add r hν hS ha hl hn hu hv ht he hv' (w := -(u : ℂ)) (by simp),
    (clock_heat_commute r hν hS ha hl hn hu hv ht he hs (w := (u : ℂ)) (by simp)).eq]
  simp only [mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
