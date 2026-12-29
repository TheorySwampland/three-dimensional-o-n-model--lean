module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Fitted
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Positivity

/-! The three probe readings use disjoint tests in a common finite box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Contact

open Filter MeasureTheory Set Real StatisticalMechanics Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t x : ℕ → ℝ}
  {U : Ultrafilter ℕ} {s u v : ℝ} {e : ℝ → ℝ}

def test (t : ℕ → ℝ) (ω : ℕ → Circle × ℂ) (R : Set ℂ) : Light.Patch :=
  fun i _ => sites (ω i) (magnify (exp (t i)) R)

def center (t x : ℕ → ℝ) (ω : ℕ → Circle × ℂ) : Light.Patch :=
  fun i _ => sites (ω i) (ball 0 (exp (t i)*exp (x i)))

def joint (t x : ℕ → ℝ) (ω : ℕ → Circle × ℂ) (L : Set ℂ) : Light.Patch :=
  fun i _ => sites (ω i) (ball 0 (exp (t i)*exp (x i)) ∪ magnify (exp (t i)) L)

theorem fit (t : ℕ → ℝ) (ω : ℕ → Circle × ℂ) (hx : Tendsto x U (𝓝 s))
    (hu : 0 < u) (hv : 0 < v)
    {L R : Set ℂ} (hp : ArmProbe (exp s) (u*exp s) (v*exp s) L R) :
    Light.Fitted U (test t ω R) (center t x ω) (joint t x ω L) := by
  have hT : ∀ᶠ i in U, 0 < exp (t i) := .of_forall fun _ => exp_pos _
  have hl := eventually_magnify_subset_wing hp.left hp.left_inside hx.rexp hT
  have hr := eventually_magnify_subset_wing hp.right hp.right_inside hx.rexp hT
  filter_upwards [hl,hr] with i h₁ h₂
  simp only [mul_neg,mul_zero] at h₁ h₂

  have hd : Disjoint (magnify (exp (t i)) R) (ball 0 (exp (t i)*exp (x i))) :=
    Set.disjoint_left.mpr fun _ hy hz => (h₂ hy).2 hz
  have hq : Disjoint (magnify (exp (t i)) L) (magnify (exp (t i)) R) :=
    (wing_disjoint _ (by positivity : 0 ≤ exp (t i)*(u*exp s))
      (by positivity : 0 ≤ exp (t i)*(v*exp s))).mono h₁ h₂
  have hL := hp.left.magnify (exp_pos (t i))
  have hR := hp.right.magnify (exp_pos (t i))
  have hC := window_ball (0:ℂ) (exp (t i)*exp (x i))
  have hD := sites_disjoint hR hC hd (ω i)
  have hB := sites_disjoint hR (hC.union hL) (disjoint_union_right.mpr ⟨hd,hq.symm⟩) (ω i)
  unfold test center joint
  filter_upwards [Plane.Limit.eventually_layer (sites (ω i) (magnify (exp (t i)) R)),
    Plane.Limit.eventually_layer (sites (ω i) (ball 0 (exp (t i)*exp (x i)))),
    Plane.Limit.eventually_layer
      (sites (ω i) (ball 0 (exp (t i)*exp (x i)) ∪ magnify (exp (t i)) L))]
    with _ h₃ h₄ h₅
  exact ⟨hD,hB,h₃,h₄,h₅⟩

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
