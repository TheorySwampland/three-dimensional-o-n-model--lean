module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariant

/-! The time column of the physical stress tensor differentiates every
smooth local operator on the full physical Hilbert space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Critical Filter MeasureTheory StatisticalMechanics NonGaussian
open Axis.Purity.Insert (Grid Column germ)
open Axis.Probe (Letter Traces)
open Equator.Loop.Time
open Light.Plane (nested_le origin localNet Hilbert)
open Planar.Recovery.Plane (Realization space)
open Planar.Recovery.Plane.Embedding (j j_heat j_vacuum)
open Planar.Recovery.Plane.Cone.Physical (translation)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure g.Q π Y (Element.sample g))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))

local notation "v₀" => nested_le U hW
local notation "Ω" => origin hν v₀ g.tends
local notation "J₀" => j r hν g.raw g.vanishing g.limit hn g.large v₀ g.speed g.scale
local notation "G₀" => Recovery.Plane.Physical.ground hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale
local notation "R₀" => travel (translation hν hW g.tends)
local notation "κ" => (fun a : ℝ => Light.Plane.time hν v₀ g.tends ((a:ℂ)*Complex.I))

open Critical.Interaction
open Axis.Dilation (Space Speed)
open Axis.Purity.Insert (germ_symmetric germ_scales)
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Entropy.Sector (Rays)

local notation "H" => Hilbert hν v₀ g.tends
local notation "T₀" => translation hν hW g.tends

include r in
theorem implements_time (X : Column g)
    (hc : Conformal (Equator.Magnetic.kernel g.Q) X.Δ)
    (K : Kinematics G₀) (hD : DiskLaw G₀) (hY : Rays G₀)
    {V : ℝ → Motion H} (hV : Space G₀ T₀ V) (h : Speed G₀ T₀)
    {b : ℝ} (hb : 0 < b) {A : H →L[ℂ] H}
    (hA : A ∈ smooth (time R₀) ((G₀).net.alg (near b))) (v : orbit (time R₀)) :
    derive (time R₀) A v =
      ((germ hW X).heated (travel_shift T₀) (plane_commute hν hW g.tends)).field
        (plane_clock hν hW g.tends) (window b hb) ⟨A v,smooth_orbit hA v.property⟩ -
      A (((germ hW X).heated (travel_shift T₀) (plane_commute hν hW g.tends)).field
        (plane_clock hν hW g.tends) (window b hb) v) := by
  obtain ⟨_,_,hm,_,_⟩ := Equator.Magnetic.reconstructs hν g.raw g.probe g.cluster
  obtain ⟨T⟩ := Axis.Probe.traces hν g.raw g.probe g.cluster hm.1
  exact Magnetic.charge hW r hn X (Jump.jump hW r hn X T) hV h (h.dilates hV)
    (germ_symmetric hW r hn X hV) (germ_scales hW r hn X hV hc K hD hY h) hb hA v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
