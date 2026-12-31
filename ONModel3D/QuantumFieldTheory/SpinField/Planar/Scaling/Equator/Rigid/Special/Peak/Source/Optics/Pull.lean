module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Pull.Basic
import Mathlib.Tactic.Ring

/-! A round aperture of log radius −r in the target chart is
centered at log radius −r−log k in the original chart. Its
counterterm transforms with the very same length shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Critical Stress.Fixed
open Decay (pull Distorts)
open Deformation (Changes Drift reading)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {C d : ℝ} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {p q : Point 2}
    {g : Point 2 → Point 2} {k f j ω η : Point 2 → ℝ}

def preimage (g : Point 2 → Point 2) (k f ω : Point 2 → ℝ) (φ : ℝ → ℝ) (p : Point 2) :=
  Deformation.reading φ (f p) (ω p) (log (k p)) (pull g k p)

def target (φ : ℝ → ℝ) (j η : Point 2 → ℝ) (p : Point 2) (w : ℝ × ℝ) :=
  Decay.standard (exp (-w.1)) (exp (-w.2)) (coefficientValue φ w.1 (j p) (η p))

theorem related (hg : Distorts g k) (hp : 0 < k p) :
    ∀ᶠ r in atTop, Related g k p (pull g k p (exp (-(r+log (k p))))) (cut (exp (-r))) := by
  obtain ⟨_,_,hh⟩ := hg p hp
  filter_upwards [(Deformation.radius (log (k p))).eventually hh] with r hr
  refine ⟨⟨_,hr.1⟩,⟨_,Decay.round (exp_pos _)⟩,fun z hz => ?_⟩
  rw [pull,add_sub_cancel,ite_eq_left hz,neg_add,exp_add,exp_neg (log _),exp_log hp,
    mul_left_comm,mul_inv_cancel₀ hp.ne',mul_one]

theorem matches_target (hg : Distorts g k) (hp : 0 < k p)
    (hf : j (g p) = k p ^ (-d) * f p) (hω : η (g p) = ω p + log (k p)) (φ : ℝ → ℝ) :
    ∀ᶠ w in shrinking, Matches d g k p (preimage g k f ω φ p w) (target φ j η (g p) w) := by
  rw [shrinking,eventually_curry_iff]
  filter_upwards [related hg hp] with r hr
  filter_upwards [related hg hp] with s hs
  refine ⟨hr,hs,?_⟩
  simp only [preimage,Deformation.reading,target,Decay.standard,coefficientValue,hf,hω]
  ring

theorem pull_limit (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hx : Mixed.Scalar u (time F) (Reference.reading F a)) (hd : Drift φ)
    (hc : Conformal A d g k f j) (hg : Distorts g k)
    (hn : 0 ≤ f) (hs : ContDiff ℝ 1 f) (hw : Continuous ω)
    (hη : ∀ z, 0 < k z → η (g z) = ω z + log (k z))
    (hpq : p ≠ q) (hp : 0 < k p) (hq : 0 < k q) :
    Tendsto (fun w => k p ^ 3 * k q ^ 3 * fixedPair A φ j η (g p) (g q) w)
      shrinking (𝓝 (compactPair A φ f ω p q)) := by
  have h₁ : Changes (pull g k p) := hg _ hp
  have h₂ : Changes (pull g k q) := hg _ hq
  refine (translated h A hx hd hc.left hn hs hw hpq h₁ h₂ (log (k p)) (log (k q))).congr' ?_
  filter_upwards [matches_target hg hp (hc.source p hp) (hη p hp) φ,
    matches_target hg hq (hc.source q hq) (hη q hq) φ] with w h₃ h₄
  have he := hc.pair hp hq hpq h₃ h₄
  simp only [target,Decay.standard_eq] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics
end
