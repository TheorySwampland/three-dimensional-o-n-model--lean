module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Response.Tame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Response.Whole
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tame.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Square-exponential control in the full spherical law. The
scale pays separately for the spherical first moment and the
vacuum norm of one magnetic reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Response

open Critical Critical.Interaction MeasureTheory Real
open NonGaussian (betaChi)
open Collision (Window State)
open Sphere.Probe (valued)
open Selection.Letter.Packet.Field.Plane (zeroMirror)

variable {s M d : ℝ}

theorem tame_of_laplace {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Ξ → ℝ} (hx : Measurable X)
    (hs : 0 < s) (hM : M ≤ s) (hd : 0 ≤ d) (hd' : d ≤ s)
    (hi : ∀ t : ℝ, Integrable (fun w => exp (t*X w)) P)
    (hb : ∀ t : ℝ, (∫ w, exp (t*X w) ∂P) ≤ exp (|t| * M + (|t| *d)^2)) :
    Tame P rate (s*scaleFactor) X := by
  let Z := fun w => X w/s
  have hm : Measurable Z := hx.div_const _
  have hh (n : ℕ) : Integrable (fun w => exp (n*|Z w|)) P ∧
      (∫ w, exp (n*|Z w|) ∂P) ≤ 2*exp ((n:ℝ)+n^2) := by
    let t : ℝ := n/s
    have ht : 0 ≤ t := by unfold t; positivity
    have h₀ (w) : exp (n*|Z w|) ≤ exp (t*X w)+exp (-t*X w) := by
      rw [show (n:ℝ)*|Z w| = t*|X w| by unfold t Z; rw [abs_div,abs_of_pos hs]; ring]
      rcases le_total 0 (X w) with h|h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (exp_pos _).le
      rw [abs_of_nonpos h,mul_neg,neg_mul]
      exact le_add_of_nonneg_left (exp_pos _).le
    have hg : Integrable (fun w => exp (n*|Z w|)) P :=
      ((hi t).add (hi (-t))).mono' (by fun_prop) (.of_forall fun w =>
        (norm_of_nonneg (exp_pos _).le).trans_le (h₀ _))
    refine ⟨hg,(integral_mono hg ((hi t).add (hi (-t))) h₀).trans ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add (hi t) (hi (-t)),two_mul]
    have hp : t*s = n := div_mul_cancel₀ _ hs.ne'
    have hv : exp (t*M+(t*d)^2) ≤ exp ((n:ℝ)+n^2) :=
      exp_le_exp.mpr (add_le_add ((mul_le_mul_of_nonneg_left hM ht).trans_eq hp)
        (pow_le_pow_left₀ (mul_nonneg ht hd) ((mul_le_mul_of_nonneg_left hd' ht).trans_eq hp) _))
    refine (add_le_add (hb t) (hb (-t))).trans ?_
    rw [abs_neg,abs_of_nonneg ht]
    exact add_le_add hv hv
  have ht := tame_of_coins hm (fun n => (hh n).1) (fun n => (hh n).2)
  exact (ht.const_mul hs.ne').congr (.of_forall fun w => mul_div_cancel₀ _ hs.ne')

variable {ν : State} {S : LatticeFamily} {p f : RealTest} {Q : FieldLaw 2} {Δ T : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

include hν hS hp hQ hd hz in
theorem window (hc : Stress.ConformalLaw (Rigid.normalizedLaw Q) Δ)
    (hT : 0 ≤ T) (hf : Window f) (hs : 0 < s)
    (hm : slope (Sphere.calibrate hν hS hp hQ hd).2.1 T f ≤ s)
    (hn : ‖valued (Sphere.calibrate hν hS hp hQ hd).2.1 f‖ ≤ s) :
    let hu := (Sphere.calibrate hν hS hp hQ hd).2.1
    Tame (Q.toMeasure.tilted (fun w => T * Sphere.whole hu w)) rate (s*scaleFactor) (valued hu f) := by
  intro hu
  have hh := Sphere.calibrate hν hS hp hQ hd
  have hi := Sphere.whole_laplace hu hh.2.2 hh.1 hz T
  let := isProbabilityMeasure_tilted hi
  refine (tame_of_laplace (Level.value_measurable _ _) hs hm (norm_nonneg _) hn ?_
    (laplace hz hν hS hp hQ hd hc hT hf)).congr ?_
  · intro t
    rw [integrable_tilted_iff hi]
    exact (Sphere.Probe.whole_square hu hh.2.2 hh.1 hz T).integrable_mul
      (exponential_mem hu hh.2.2 hf t)
  exact (Sphere.Probe.valued_ae hu f).symm.filter_mono (tilted_absolutelyContinuous _ _).ae_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Response
end
