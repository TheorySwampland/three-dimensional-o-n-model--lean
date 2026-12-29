module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Comparison

/-! The actual lattice susceptibility unit meets the marked
rotation schedule for every fixed word at the report spacing. -/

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

open Chain.Marked (radial)
open Chain.Variation (modest)

theorem spacing (hp : Parameters α κ) :
    Tendsto (reportScale α κ) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(reportScale_bound hp.alpha hp.kappa).tendsto_zero,
    Eventually.of_forall fun _ => reportScale_pos ..⟩

theorem scheduled (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) :
    ∀ᶠ n in atTop,
      Chain.Marked.Setting ν W (varianceUnit ν (Threshold.twoPoint_nonneg hν))
        k n (reportScale α κ n) (Nets.angular n) (reportSize α n) := by
  have hl : Tendsto (fun n => (reportSize α n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Mesh.tendsto_size hp.alpha)
  have ht := (reportScale_bound hp.alpha hp.kappa).tendsto_zero
  filter_upwards [eventually_gt_atTop 0,
    ht.eventually_le_const (by norm_num : (0 : ℝ) < 1/128),
    hl.eventually_ge_atTop 1, Nets.schedule W hp hk hc hr, hl.eventually (modest W hk),
    hl.eventually_ge_atTop (Chain.Report.floorCost radial 4),
    hl.eventually (modest radial (by norm_num : (4 : ℝ) ≤ 4))] with n hn hs h₁ hd hw hR hv
  have hh := reportScale_pos α κ n
  refine External.setting (Threshold.twoPoint_nonneg hν) hn hh (by linarith only [hs])
    (Chain.Marked.large_pitch hp le_rfl h₁) (hd _ ?_) hw hR hv
  exact div_le_self (mul_nonneg (Nat.cast_nonneg _) hh.le) one_le_two

theorem scope {n : ℕ} (hA : 1 < A)
    (hh : 40000 ≤ (reportScale α κ n)⁻¹)
    (hs : 2 * depth A (reportScale α κ n) ^ 3 ≤ reportSize α n)
    {d : ℝ} (hd : d ≤ (reportScale α κ n)⁻¹) :
    2 * Price.span d ≤ Real.exp (reportSize α n) / 32 := by
  let L := (reportSize α n : ℝ)
  let r := (reportScale α κ n)⁻¹
  have hr : r = Real.exp (L ^ κ) := by rw [show r = (Real.exp (-(L ^ κ)))⁻¹ from rfl,
    Real.exp_neg, inv_inv]
  have hL : 0 ≤ L ^ κ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h₀ : 1 ≤ 1 + L ^ κ := le_add_of_nonneg_right hL
  have hm : L ^ κ ≤ depth A (reportScale α κ n) := by
    rw [depth, reportScale_log]
    exact (le_add_of_nonneg_left zero_le_one).trans
      ((Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le h₀ hA.le))
  have h₁ := depth_one (zero_lt_one.trans hA).le (reportScale_pos α κ n) (reportScale_le_one ..)
  have he : r * r ≤ Real.exp L := by
    rw [hr, ← Real.exp_add, Real.exp_le_exp, ← two_mul]
    exact (mul_le_mul_of_nonneg_left
      (hm.trans (le_self_pow₀ h₁ (by decide : 3 ≠ 0))) zero_le_two).trans hs
  change d ≤ r at hd
  change 40000 ≤ r at hh
  change 2 * Price.span d ≤ Real.exp L / 32
  unfold Price.span
  linarith only [hd,hh,he,mul_le_mul_of_nonneg_right hh
    (show 0 ≤ r by linarith only [hh])]

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
