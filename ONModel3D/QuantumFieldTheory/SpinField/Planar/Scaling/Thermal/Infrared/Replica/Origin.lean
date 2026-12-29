module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Origin.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Bond
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Heated
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both source observables belong to the cone of centered cosine
responses on the original lattice. The dipole is expanded by positive
linearity at its two magnetic slots, before the cubic average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY (Charge)
open NonGaussian.Dipole (corr corr_inv)
open Critical Collision
open scoped ComplexConjugate

variable {ν : State}

private theorem add_angular {v w : Word → ℝ} (h : Angular ν v) (h' : Angular ν w) :
    Angular ν (v+w) := by
  refine ⟨by rw [Pi.add_apply,h.unit,h'.unit,add_zero],fun L hl hp => ?_⟩
  rw [map_add]
  exact add_nonneg (h.positive L hl hp) (h'.positive L hl hp)

private theorem mix {X Y : Observable} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : Angular ν (reads ν (center ν X))) (hy : Angular ν (reads ν (center ν Y))) :
    Angular ν (reads ν (center ν (a • X + b • Y))) := by
  have he : center ν (a • X + b • Y) = a • center ν X + b • center ν Y := by
    have hi (F : Observable) : Integrable (fun σ => F σ) ν.toMeasure :=
      F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    ext σ
    simp only [center,ContinuousMap.sub_apply,ContinuousMap.const_apply,ContinuousMap.add_apply,
      ContinuousMap.smul_apply,smul_eq_mul]
    rw [integral_add ((hi X).const_mul _) ((hi Y).const_mul _),integral_const_mul,integral_const_mul]
    ring
  rw [he,reads_add,reads_smul,reads_smul]
  exact add_angular (hx.smul ha) (hy.smul hb)

open Collision.Removal

private def realPair (u v : Test) : Observable :=
  ⟨fun σ => (u σ * conj (v σ)).re,
    Complex.continuous_re.comp (u.continuous.mul (Complex.continuous_conj.comp v.continuous))⟩

private theorem angular_pair (ν : State) {u v : Test} (hu : Removal.Positive u) (hv : Removal.Positive v) :
    Angular ν (reads ν (center ν (realPair u v))) := by
  induction hu with
  | atom x =>
    induction hv with
    | atom y =>
      have he : realPair (spin x) (spin y) = cosine (XY.evaluation x / XY.evaluation y) := by
        ext σ
        change ((XY.point (σ x) : ℂ) * conj (XY.point (σ y) : ℂ)).re =
          XY.re (XY.point (σ x) / XY.point (σ y))
        rw [XY.re,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj]
      rw [he,reads_center]
      exact Angular.single ν _
    | @mix v w a b _ _ ha hb ih ih' =>
      have he : realPair (spin x) (a • v + b • w) =
          a • realPair (spin x) v + b • realPair (spin x) w := by
        ext σ
        simp only [realPair,ContinuousMap.smul_apply,ContinuousMap.add_apply,
          ContinuousMap.coe_mk,smul_eq_mul,Complex.real_smul,map_add,map_mul,
          Complex.conj_ofReal,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
        ring
      rw [he]
      exact mix ha hb ih ih'
  | @mix x y a b _ _ ha hb ih ih' =>
    have he : realPair (a • x + b • y) v = a • realPair x v + b • realPair y v := by
      ext σ
      simp only [realPair,ContinuousMap.smul_apply,ContinuousMap.add_apply,
        ContinuousMap.coe_mk,smul_eq_mul,Complex.real_smul,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im]
      ring
    rw [he]
    exact mix ha hb ih ih'

theorem probe (R : Row) (G : ℝ → ℝ) {H : Dipole} {r : ℝ} (h₁ : Window H.1) (h₂ : Window H.2)
    (hr : 0 < r) (hG : 0 < G r) : Angular R.state (reads R.state (R.probe G H r)) := by
  rw [Row.probe,inner,reads_smul,reads_sum]
  refine Angular.smul (Angular.sum ?_) (by positivity)
  intro γ
  have hw := Dipole.Admissible.scale (Dipole.Admissible.rotate (H := H) ⟨h₁,h₂⟩ γ) hr
  exact angular_pair R.state (sample_positive R.raw R.z (reciprocal R.n R.pos) hw.1)
    (sample_positive R.raw R.z (reciprocal R.n R.pos) hw.2)

theorem bond (ν : State) : Angular ν (reads ν (Thermal.Unit.U ν 0)) := by
  let p := XY.evaluation (0 : Site) / XY.evaluation (target (0,0))
  have he : bondValue 2 (0,0) = cosine p := by
    ext σ
    rw [bondValue_apply,XY.inner_eq]
    rfl
  have hu : Thermal.Unit.U ν 0 = center ν (cosine p) := by
    rw [Thermal.Unit.U,he]
    rfl
  rw [hu,reads_center]
  exact Angular.single ν _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica
end
