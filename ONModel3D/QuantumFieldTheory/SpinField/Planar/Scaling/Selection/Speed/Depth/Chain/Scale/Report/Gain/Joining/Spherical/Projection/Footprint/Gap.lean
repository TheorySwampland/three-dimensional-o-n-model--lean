module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Similarity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pay the sphere gap directly by the gap in the inserted
slot. The coefficient is fixed before choosing a site or a depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open QFTInfra.Foundation (Point radius)
open Atlas (Space)
open MeasureTheory Set Metric
open scoped ENNReal

namespace Footprint

variable {z : Space} {s ρ : ℝ}
    {ι : Type*} [Fintype ι] {p : ι → Point 2} {a : ι → ℝ}

open Network.Volume (omega mass_scale omega_scale omega_translate)

theorem gap (hz : ‖z‖ = 1) (hx : ∀ i, 1/8 ≤ Atlas.unit (p i))
    (ha : ∀ i, 0 < a i) (hs : 0 ≤ s) (hr : s ≤ 1/8) :
    Atlas.Gap.total (Atlas.chart z ∘ p) (fun i => Atlas.unit (p i)*a i) s ≤
      32^3 * omega p a (32*s) := by
  let k : ℝ := 1/32
  have hk : 0 < k := by unfold k; norm_num
  have he (r : ℝ) : k*(32*r) = r := by unfold k; ring
  have hc := omega_scale p a hk (show 0 ≤ 32*s by positivity)
  rw [he] at hc
  rw [← hc,Atlas.Gap.total,omega,← integral_const_mul]
  refine setIntegral_mono_on
    (Atlas.Gap.integrable (fun i => mul_pos (Atlas.unit_pos (p i)) (ha i)) _ s)
    ((Network.Volume.integrable _ _ s (fun i => mul_pos hk (ha i))).const_mul _)
    measurableSet_Ioc fun r h => ?_
  rw [Atlas.Gap.density,Network.Volume.density,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((area hz hx ha (h.2.trans hr)).trans ?_) (by positivity)
  have hm := mass_scale p a hk (32*r)
  rw [he] at hm
  rw [hm,← mul_assoc,show 32^3*k^3 = 1 by unfold k; norm_num,one_mul]

theorem scaled (hz : ‖z‖ = 1) (c : Point 2)
    (hx : ∀ i, 1/8 ≤ Atlas.unit (ρ • p i + c)) (ha : ∀ i, 0 < a i)
    (hs : 0 ≤ s) (hr : s ≤ 1/8) (hρ : 0 < ρ) (hd : 16*s ≤ ρ) :
    Atlas.Gap.total (Atlas.chart z ∘ fun i => ρ • p i + c)
      (fun i => Atlas.unit (ρ • p i + c)*(ρ*a i)) s ≤ 32^3 * omega p a 2 := by
  have hh := gap (p := fun i => ρ • p i + c) (a := fun i => ρ*a i)
    hz hx (fun i => mul_pos hρ (ha i)) hs hr
  rw [omega_translate] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← omega_scale p a hρ (by norm_num : (0:ℝ) ≤ 2)]
  exact Network.Flow.omega_mono (fun i => mul_pos hρ (ha i)) (by linarith)

end Footprint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
