module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Gauge

/-! Radial control and normalization of the reference leg depend
only on the common gauge and its first reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical.Interaction Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open Collision.Ring (Gauge)
open Pole (tip tip_norm)
open scoped Topology

variable {ν : Path} {z : UnitFn} {S : LatticeFamily} {μ : FieldLaw 2}
    {Γ : Gauge} {x : Point 2} {U : Tail}

theorem Control.singular (h : Control ν z Γ) : Tendsto Γ.radial (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨t,ht,hB⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (h.small.eventually (eventually_ge_atTop (16 * B)))).exists
  obtain ⟨r,hr,hrt,hc⟩ := h.record ht
  have hl := hB.trans ((h.anti hr hrt).trans (hc hr (by linarith only [hr])))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with s hs hsr
  exact (le_of_mul_le_mul_left hl (by norm_num : (0:ℝ)<16)).trans (h.decrease hs hsr.le)

theorem tendsto_origin_at {ι : Type*} {L : Filter ι}
    {p : ι → Point 2} (h : Control ν z Γ)
    (hp : Tendsto p L (𝓝 x)) (hx : x ≠ 0) :
    Tendsto (fun i => Γ.kernel 0 (p i)) L (𝓝 (Γ.kernel 0 x)) := by
  have hr := radius_pos (sub_ne_zero.mpr hx.symm)
  exact (h.continuous hr).tendsto.comp
    ((radius_continuous.tendsto _).comp (hp.const_sub 0))

namespace Leg

theorem unit_tip_at (h : SampleAt ν S z μ Γ U) : UnitAt Γ tip :=
  ⟨tip_norm,h.tip⟩

theorem base_le_at (h : SampleAt ν S z μ Γ U) : baseAt Γ ≤ 1 := by
  have hp : 1 ≤ Γ.rate (1/2) := h.unit.ge.trans
    ((h.control.dom zero_lt_one).trans (h.control.anti (by norm_num) (by norm_num)))
  exact one_div_le_one_div_of_le zero_lt_one (by linarith only [hp]) |>.trans_eq (one_div_one)

end Leg
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
