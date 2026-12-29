module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.More.Uniform

/-! Uniform choices on the actual report sequence, including
all physical radii up to the reciprocal report fraction. -/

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

open Response.Annulus (charge)

theorem equipped (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hs : κ*A*3 < 1) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      ∀ d : ℝ, 0 < d → d ≤ h⁻¹ →
        Equipped ν W (varianceUnit ν (Threshold.twoPoint_nonneg hν)) k m n h (depth A h) d
          (Nets.angular n) (reportSize α n) := by
  have h₀ := zero_lt_one.trans hA
  have hl : Tendsto (fun n => (reportSize α n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Mesh.tendsto_size hp.alpha)
  have hu := tendsto_inv_nhdsGT_zero.comp (spacing hp)
  have hC := Grid.Net.capacity_pos k
  filter_upwards [scheduled hν W hk hc hr hp, hl.eventually Probe.eventually_motionAt,
    (Nets.depth_tendsto hp h₀).eventually_ge_atTop 524288,
    hu.eventually_ge_atTop 40000, Nets.fits hp h₀ hs zero_le_two,
    Nets.fits hp h₀ hs (by positivity : (0:ℝ) ≤ Grid.Net.capacity k * 4 ^ 3 + 2 * m)]
      with n ht hv hM hh hf hg
  intro h d hd hd'
  let M := depth A h
  change 524288 ≤ M at hM
  have hm : 1 ≤ M := by linarith only [hM]
  change (Grid.Net.capacity k * 4 ^ 3 + 2 * m) * M ^ 3 ≤ _ at hg
  have hz := one_le_pow₀ hm (n := 3)
  refine ⟨ht, hv, ?_, scope hA hh hf hd', hM, ?_, hd⟩
  · change Grid.Net.capacity k * (4 * M) ^ 3 + 2 * m ≤ _
    exact (add_le_add le_rfl
      (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 2*m) hz)).trans
        (le_trans (le_of_eq (by ring)) hg)
  · exact ((le_self_pow₀ hm (by decide : 3 ≠ 0)).trans
      (le_mul_of_one_le_left (zero_le_one.trans hz) one_le_two)).trans hf

theorem supply {W : Grid.Window} (hk : 4 ≤ (k : ℝ))
    (hp : Parameters α κ) (hA : 0 < A) (hu : Rigid.More.Uniform m ν W k D β P) :
    ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      let M := depth A h
      ∃ N : Nets, N.k = k ∧ N.D = D ∧ N.length false = n * h ∧ N.Comparable ∧
        Rigid.More.Estimated m N false ν W M (charge P β M) := by
  obtain ⟨ℓ₀,M₀,hv⟩ := hu.eventually_estimated
  filter_upwards [hp.length.eventually_ge_atTop ℓ₀, hp.length.eventually_ge_atTop (4 * k),
    (Nets.depth_tendsto hp hA).eventually_ge_atTop M₀] with n hℓ hs hM
  intro h M
  let N := Response.Root.design k D A h n hk hs
    (depth_one hA.le (reportScale_pos ..) (reportScale_le_one ..))
  refine ⟨N,rfl,rfl,rfl,?_,hv M hM N rfl rfl false hℓ⟩
  intro b c
  change n * h ≤ 2 * (n * h)
  exact le_mul_of_one_le_left (N.length_pos b).le one_le_two

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
