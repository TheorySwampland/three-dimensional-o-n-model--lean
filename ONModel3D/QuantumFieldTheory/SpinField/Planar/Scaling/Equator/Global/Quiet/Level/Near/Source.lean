module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Skew
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Bridge.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Rate.Equator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! The two bridge generators have the required averaged charge
at every physical source. Combined with the uniform rim estimate
this supplies the near-field hypothesis of the tip argument. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Real
open Loop.Source (strength)
open Planar.Recovery.Plane (mirror_preserving)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (Q : FieldLaw 2)

theorem onBridge : OnBridge hν hS hp Q := by
  intro hQ Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha he G K hD hY
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨h₁,h₂,-,-⟩ := hg.calibrated hν hS hp hQ hd
  have hΔ : Δ ∈ Set.Ioo (1/2:ℝ) (3/4) :=
    ⟨by linarith only [h₁,hg.gap],by linarith only [h₂,hg.gap]⟩
  have hz := mirror_preserving hν hS (a := Selection.Speed.spacing ∘ t) hl
  have hC := Corner.circles hν hS hp hQ Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  obtain ⟨κ,b,N,e,hN,he',hb⟩ := Rate.uniform_bridge hν hS hp hQ hd hc hΔ
  refine ⟨e,he',?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with T hT hT'
  intro θ hθ
  obtain ⟨hcos,hm,C,h,hp'⟩ := hT θ hθ
  have hZ := Bridge.physical r hν hS ha hl hn hu hW ht he hp hQ hd hc K hD hY hC h
  exact (Bridge.actual hν hS hp hQ hd hc hz h hm hN hcos (in_arc hθ) hT' rfl hZ).trans hp'

theorem onSource : OnSource hν hS hp Q Level.Near :=
  near_of_bridge hν hS hp (onBridge hν hS hp Q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near
