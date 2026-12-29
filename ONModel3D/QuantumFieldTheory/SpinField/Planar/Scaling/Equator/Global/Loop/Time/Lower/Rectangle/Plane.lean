module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rows
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Partition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Strip

/-! The limiting strip rate on the critical free plane controls the
flat rail cost through the two rectangle packings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter MeasureTheory StatisticalMechanics Real
open NonGaussian (betaChi)
open Plane (entropy)
open UniqueCFT.Entropy.Sweep (pairLog)
open Window.Pulse

open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {s z : ℝ} {Q : ℝ → ℝ → ℝ → Prop}

theorem plane_rate (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop)
    (hz : StripLimit (entropy ν) t U s z)
    (hr : Reaches (entropy ν) (fun i => exp (t i + s)) U Q) :
    (z : EReal) ≤ limsup (Line.rate Q) atTop := by
  have h := Plane.box hν
  have hs := Plane.strip hν
  obtain ⟨_, _, hc, hd, hw⟩ := Prior.rectangle
  obtain ⟨_, hk, hx⟩ := Bound.pair hν
  have ht' : Tendsto (fun i => t i + s) (U : Filter ℕ) atTop :=
    tendsto_atTop_add_const_right (U : Filter ℕ) s ht
  have hM : Tendsto (fun i => Real.exp (t i + s)) (U : Filter ℕ) atTop :=
    Real.tendsto_exp_atTop.comp ht'
  refine rate (l := U) (M := fun i => exp (t i + s)) hs (h.buffered hc hd hw) (h.separated hd hw) (h.partition hs.translate hc hw)
    hx hk hc hM ?_ hr
  simpa only [pairLog] using hz (fun _ => s) tendsto_const_nhds

theorem plane_line {G : ℝ → ℝ} {a : Rail.Ledger G} {C ρ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop)
    (hz : StripLimit (entropy ν) t U s z)
    (hr : Reaches (entropy ν) (fun i => exp (t i + s)) U Q)
    (h : Line.Detector Q a ρ) (hρ : ρ < 1) (hc : Line.Copies Q C ρ) :
    a.Line z :=
  h.line hρ hc (plane_rate hν ht hz hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
