module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Optical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Pull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Covariance of the actual calibrated pair, including the
logarithmic length and two different local multipliers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Stress.Fixed
open Deformation (Drift)
open Motion (LengthPair Carries mapped multiplier)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {C d : ℝ} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ}
    {g : Point 2 → Point 2} {k : Point 2 → ℝ}

def result {t : ℕ → ℝ} {X : ℕ → Observable} (A : Mixed.Table u ν t X)
    (φ : ℝ → ℝ) (d : ℝ) : LengthPair :=
  fun L => compactPair A φ (intensity d L) L

variable (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hx : Mixed.Scalar u (time F) (Reference.reading F a)) (hd : Drift φ) (hD : 2 ≤ d)

include h hx hd hD

theorem carries (hc : Paired A d g k) (hg : Cloud.Chart g k)
    (hp : Decay.Distorts g k) (ho : Decay.Optical g k) :
    Carries (result A φ d) g k := by
  intro L M hL hM p q hpq h₁ h₂
  have he : Conformal A d g k (intensity d L) (intensity d M) := by
    refine ⟨hc,hg,whole hD hL,ho d hD L M hL hM,fun z hz => ?_⟩
    rw [intensity,intensity,hM _ hz,Real.rpow_def_of_pos hz,← exp_add]
    congr 1
    ring
  have hw := smooth hL
  have hs : ContDiff ℝ 1 (intensity d L) := (contDiff_const.mul hw).exp
  have ht := pull_limit h A hx hd he hp (fun _ => (exp_pos _).le) hs hw.continuous hM hpq h₁ h₂
  have hh := ht.const_mul ((k p)⁻¹ ^ 3 * (k q)⁻¹ ^ 3)
  have ht' : Tendsto (fixedPair A φ (intensity d M) M (g p) (g q)) shrinking
      (𝓝 ((k p)⁻¹ ^ 3 * (k q)⁻¹ ^ 3 * result A φ d L p q)) := by
    refine hh.congr fun w => ?_
    field_simp
  exact ht'.limUnder_eq

theorem turn (hc : ∀ p, Paired A d (Equator.Quiet.Sphere.turn p)
      (Equator.Quiet.Sphere.factor p)) (p : Point 2) :
    Carries (result A φ d) (Equator.Quiet.Sphere.turn p) (Equator.Quiet.Sphere.factor p) :=
  carries h A hx hd hD (hc p) (chart_turn p) (Decay.distorts_turn p) (Decay.optical_turn p)

theorem move (hc : ∀ t : ℝ, ∀ s > (0:ℝ), ∀ p v,
    Paired A d (mapped t s p v) (multiplier t s p v)) (t : ℝ) {s : ℝ}
    (hs : 0 < s) (p : Point 2) (v : ℝ) :
    Carries (result A φ d) (mapped t s p v) (multiplier t s p v) :=
  carries h A hx hd hD (hc t s hs p v) (chart_mapped t hs p v)
    (Decay.distorts_mapped t hs p v) (Decay.optical_mapped t hs p v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics
end
