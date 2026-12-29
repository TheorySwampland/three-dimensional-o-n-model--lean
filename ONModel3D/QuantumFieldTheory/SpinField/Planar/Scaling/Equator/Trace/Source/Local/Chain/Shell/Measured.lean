module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Result

/-! The radial magnetic derivative and the active stress readings
agree up to every prescribed power of the observation scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Mesh.Root (Nets Trim)
open Response.Flux (Flat field)
open Response.Root (Contains localTable anchor_error)
open Selection.Observation.Estimate.Discrete.Common
open Stress (position)

namespace Shell

open Response
open Selection.Observation.Estimate.Discrete.Change
open Filter
open scoped Topology

variable {ν : Grid.Law} {α κ A D β P : ℝ} {k m : ℕ}

open Selection
open Selection.Observation.Estimate
open Selection.Observation.Estimate.Ward
open Selection.Observation.Estimate.Ward.Detector (point)
open Selection.Observation.Estimate.Discrete.Cover (horizon)
open Equator.Peak.Wall (terminal tendsto_terminal)

variable {ξ σ : ℝ}

theorem sizes (hp : Parameters α κ) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ)
    (hδ : ξ < 1/200 * (α/20) * κ) :
    ∀ᶠ t : ℝ in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let u := Speed.error ξ t ^ σ
      let M := horizon (Speed.spacing t) u
      0 < (mesh n).val*M ∧ (mesh n).val*M ≤ h⁻¹ ∧ h ≤ u := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    Discrete.Cover.eventually_sizes hξ hξ₁ hσ zero_lt_one le_rfl,
    Stokes.negligible hp hξ hδ zero_lt_one (by norm_num : (0:ℝ) < 80) 1 0 0 (2*σ)]
    with t ht hs hb
  intro n h u M
  have hh : 0 < h := reportScale_pos ..
  have hu : 0 < u := hs.positive
  have he : 80*h ≤ u^2 := by
    simp only [Real.rpow_zero, Real.rpow_one, mul_one] at hb
    rw [two_mul, Real.rpow_add (Speed.error_pos ξ t)] at hb
    exact hb.trans_eq (sq u).symm
  refine ⟨mul_pos (mesh n).property (Nat.cast_pos.mpr hs.pos), ?_, ?_⟩
  · have hv := (Discrete.Cover.Interpolation.reciprocal ht).2.1
    refine (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg M)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hs.horizon_bounds.2 zero_le_two).trans ?_
    rw [← mul_div_assoc, ← one_div, div_le_div_iff₀ (sq_pos_of_pos hu) hh, one_mul]
    change (2:ℝ)*40 * h ≤ u^2
    linarith only [he]
  · exact (le_mul_of_one_le_left hh.le (by norm_num : (1:ℝ) ≤ 80)).trans
      (he.trans ((sq u).le.trans (mul_le_of_le_one_right hu.le hs.fixed)))

theorem measured (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P) (hu : Rigid.More.Uniform m ν W k D β P)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ) (p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let u := Speed.error ξ t ^ σ
      let r := Contact.width ξ (2*σ) t
      let M := horizon (Speed.spacing t) u
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      let U := Mesh.sample (Grid.Net.reading W ν (Grid.heights k D) k) (reportScale α κ) A n
      ∀ {x : Fin m → Site} {B : Stokes.Potential},
        Stream.Experiment n r M (h * depth A h) u x B → ∀ l : Fin m → Fin 2,
          |drift ν z n h (point (mesh n) ∘ x) (point (mesh n) ∘ x) l -
            (z (mesh n)).val^m * Radial.averaged ν U l x n h M B| ≤ Speed.error ξ t ^ p := by
  have h₀ := zero_lt_one.trans hA
  filter_upwards [sizes hp hξ hξ₁ hσ hδ,
    tendsto_terminal.eventually (translated hν W hk hc hr hp hA hsize hβ hP hu 1),
    Radial.estimated hν W (Grid.heights k D) hk hp h₀.le hξ hξ₁ hσ hδ m (p+1),
    Stokes.negligible hp hξ hδ zero_lt_one zero_lt_one 1 0 0 (p+1),
    (Contact.tendsto_power hξ zero_lt_one).eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
      with t hs ht hh hp' he
  intro n h u r M z U x B e l
  have h₁ := ht hs.1 hs.2.1 hs.2.2 e l
  have hw : 0 ≤ h * depth A h := mul_nonneg (reportScale_pos ..).le
    (zero_le_one.trans (depth_one h₀.le (reportScale_pos ..) (reportScale_le_one ..)))
  have h₂ := hh hw e l
  simp only [Real.rpow_zero, Real.rpow_one, mul_one, one_mul] at hp' he
  rw [pow_one] at h₁
  refine (abs_sub_le _ _ _).trans ((add_le_add (h₁.trans hp') h₂).trans ?_)
  rw [Real.rpow_add_one (Speed.error_pos ξ t).ne']
  linarith only [mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (Speed.error_pos ξ t).le p)]

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
