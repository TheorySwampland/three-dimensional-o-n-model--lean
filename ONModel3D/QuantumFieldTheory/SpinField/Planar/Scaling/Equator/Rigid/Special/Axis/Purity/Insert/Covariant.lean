module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Covariance.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Scale

/-! The physical stress germ commutes with the stabilizer of the
magnetic plane and has scaling dimension three under future-cone
modular dilations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Critical.Interaction
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Geometry.Wedge (Motion)
open Axis.Dilation (Space Speed dilation)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Embedding (j)
open Equator.Quiet.Level.Disk (scale_keeps scale_one physical_scaling)
open Radial.Element (smooth_vacuum)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex


variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure g.Q π Y (Radial.Element.sample g))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (X : Column g)

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "J" => j r hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale
local notation "T" => Planar.Recovery.Plane.Cone.Physical.translation hν hW g.tends
local notation "G" => Planar.Recovery.Plane.Physical.ground hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale
local notation "N" => localNet hν (nested_le U hW) g.tends

set_option maxHeartbeats 1000000 in
theorem germ_symmetric {R : ℝ → Motion H} (hR : Space G T R)
    (k : Fin 3) (a : ℝ) (ha : 0 < a) :
    Radial.Symmetric N J ((germ hW X).op k a a) := by
  refine Covariance.symmetric_of_vacuum hW X hn r hR ?_ k a ha
  intro i b hb
  exact (Vacuum.transport_column hW hn X (smooth_vacuum g hW r hn)
    one_pos (V := LinearIsometryEquiv.refl ℂ H) (fun x => (congrArg J (scale_one X.scales x)).symm)
    i b hb).1

include r in
set_option maxHeartbeats 1200000 in
theorem germ_scales {R : ℝ → Motion H} (hR : Space G T R)
    (hc : Conformal (Equator.Magnetic.kernel g.Q) X.Δ) (K : Kinematics G)
    (hD : DiskLaw G) (hY : Rays G) (h : Speed G T) (s : ℝ)
    (k : Fin 3) (a : ℝ) (ha : 0 < a) (v : H) :
    dilation h.future s ((germ hW X).op k a a v) =
      Real.exp s^3 • (germ hW X).op k (Real.exp s*a) (Real.exp s*a) (dilation h.future s v) := by
  refine Covariance.dilates_of_vacuum hW X hn hR (h.dilates hR) ?_ s k a ha v
  intro u i b hb
  have hv (x) : dilation h.future u (J x) = J ((scale_keeps X.scales (Real.exp_pos u)).act x) := by
    have he := physical_scaling r hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale
      g.probe X.scales hc K hD hY hR h (Real.exp_pos u) x
    rw [Real.log_exp] at he
    exact he
  exact (Vacuum.transport_column hW hn X (smooth_vacuum g hW r hn) (Real.exp_pos u) hv i b hb).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
