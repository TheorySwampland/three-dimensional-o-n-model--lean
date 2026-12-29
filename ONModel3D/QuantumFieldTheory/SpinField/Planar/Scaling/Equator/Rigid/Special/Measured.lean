module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Measured

/-! Uniform approximation of the drift for independent velocities
by a magnetic average of the physical strain observable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter QFTInfra.Foundation
open Stress.Fixed.Construction
open Mesh
open Mesh.Root (Nets)
open Response (mesh mesh_val)
open Trace.Source.Local.Report
open Trace.Source.Local.Report.External
open Trace.Source.Local.Report.External.Shell
open Selection
open Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Ward
open Selection.Observation.Estimate.Ward.Detector (point)

variable {ν : Grid.Law} {α κ A D β P : ℝ} {k m : ℕ}

open Discrete.Cover (horizon)
open Peak.Wall (terminal tendsto_terminal)

variable {ξ σ : ℝ}

theorem measured (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P) (hu : Discrete.Change.Rigid.More.Uniform m ν W k D β P)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ) (p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let u := Speed.error ξ t ^ σ
      let r := Contact.width ξ (2*σ) t
      let M := horizon (Speed.spacing t) u
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      let U := Mesh.sample (Grid.Net.reading W ν (Grid.heights k D) k) (reportScale α κ) A n
      ∀ {x : Fin m → Site} {v : Fin m → Point 2} {B : Stokes.Potential},
        Probe n r M (h * depth A h) u x v B → ∀ l : Fin m → Fin 2,
          |drift ν z n h (point (mesh n) ∘ x) v l -
            (z (mesh n)).val^m * Radial.averaged ν U l x n h M B| ≤ Speed.error ξ t ^ p := by
  have h₀ := zero_lt_one.trans hA
  filter_upwards [sizes hp hξ hξ₁ hσ hδ,
    tendsto_terminal.eventually (translated hν W hk hc hr hp hA hsize hβ hP hu 1),
    estimated hν W (Grid.heights k D) hk hp h₀.le hξ hξ₁ hσ hδ m (p+1),
    Stokes.negligible hp hξ hδ zero_lt_one zero_lt_one 1 0 0 (p+1),
    (Contact.tendsto_power hξ zero_lt_one).eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
      with t hs ht hh hp' he
  intro n h u r M z U x v B e l
  have h₁ := ht hs.1 hs.2.1 hs.2.2 e l
  have hw : 0 ≤ h * depth A h := mul_nonneg (reportScale_pos ..).le
    (zero_le_one.trans (depth_one h₀.le (reportScale_pos ..) (reportScale_le_one ..)))
  have h₂ := hh hw e l
  simp only [Real.rpow_zero, Real.rpow_one, mul_one, one_mul] at hp' he
  rw [pow_one] at h₁
  refine (abs_sub_le _ _ _).trans ((add_le_add (h₁.trans hp') h₂).trans ?_)
  rw [Real.rpow_add_one (Speed.error_pos ξ t).ne']
  linarith only [mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (Speed.error_pos ξ t).le p)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
