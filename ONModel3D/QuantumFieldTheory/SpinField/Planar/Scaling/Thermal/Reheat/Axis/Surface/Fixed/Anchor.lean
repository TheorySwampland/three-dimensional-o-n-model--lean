module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Join.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Advance.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Transport.Table
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! For a sufficiently small fixed angular weight and opening,
the smoothed profile is absolutely bounded on every thermal row.
The moving band argument needs the bound at just one such opening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed

open MeasureTheory Real Set Filter
open Equator.Loop.Time (potential driver profile_measurable smooth_primitive)
open Equator.Loop.Time.Fixed (budget)
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open scoped Topology

variable {α p x : ℝ}

theorem window (h : Surface.Drift.Input) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ (τ : Length.Band) (s : ℝ),
      |Equator.Loop.Time.profile (entropy τ) p (s,x)| ≤ C * (1+∫ u in -R..R, budget (entropy τ) p x (s+u)) := by
  obtain ⟨_,_,_,_,_,hT,hn,ha,hK,hρ,hk⟩ := Recover.physical_of_price h hp.1 hx
    (fun _ n _ hρ ha => Advance.fixed_price h hρ zero_lt_one hp.1 hx ha n)
  exact Join.cost h hp hx hT hn ha hK hρ hk

theorem anchored (a : Surface.Drift.Input) (ha : α ∈ Ioo (0:ℝ) (1/64)) :
    Contact.Anchored α := by
  obtain ⟨p₀,hp₀,hu,h⟩ := support_small a ha.1 ha.2
  refine ⟨p₀,hp₀,fun p hp => ?_⟩
  filter_upwards [h p hp,tendsto_exp_atBot.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))] with x hs hx
  obtain ⟨B,D,hB,hD,hs⟩ := hs
  obtain ⟨C,R,hC,hR,hw⟩ := window a ⟨hp.1,hp.2.trans hu⟩ hx.le
  refine ⟨C+(C*(2*R)*exp (α*R))*B,.of_forall fun t τ => ?_⟩
  let H (t : ℝ) := Equator.Loop.Time.profile (entropy τ) p (t,x)
  have hm : Measurable H := profile_measurable (strip τ) hp.1 x
  have hh : Weighted α H 0 := Surface.Drift.profile_weighted a τ ha.1 hp.1 hx.le
  have hd := smooth_primitive ha.1 hm (Surface.Drift.driver_measurable a τ hp.1 x) hh
    (Surface.Drift.driver_weighted a τ ha.1 hp.1 hx.le)
    (Surface.Drift.driver_increment a τ hp.1 hx.le)
  obtain ⟨K,hK,hk⟩ := Surface.Drift.profile_bounds a τ hp.1
  exact ceiling ha.1 hB hC hD hR (hs τ).measurable (hs τ).nonneg (hs τ).weighted
    (hh.all ha.1 hm) hK (fun t => (hk t x hx.le).1) hd (hs τ).bound (hw τ) t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed
end
