module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Kelvin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Vacuum
import Mathlib.Tactic.Linarith

/-! A single tensor insertion on the vacuum is magnetic. This is
true after any transverse translation and for every entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion

open Critical MeasureTheory Filter NonGaussian
open Axis.Purity.Insert (Grid Column)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le origin)
open Planar.Recovery.Plane (Realization space project common)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Plane.Cone.Physical (translation translation_vacuum)
open Thermal.Dose.Transport.Physical (inverse inverse_apply inversion scaling)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open Equator.Quiet.Level.Disk (physical_radius scale_one scale_keeps kelvinChange kelvin_pairs)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Surface c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale)
    (X : Column g)

local notation "Ω" => origin hν (nested_le U hW) g.tends
local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "J" => j c hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale
local notation "Θ" => Axis.Dilation.Reality.plane hν (nested_le U hW) g.tends
local notation "R" => travel (translation hν hW g.tends)
local notation "hm₀" => common hν g.raw g.vanishing g.limit hn


open Axis.Purity.Insert.Rotation (cellValue cell_limit)
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled scaled_ball)
open Axis.Purity.Insert.Vacuum (transport_table)

variable {g}

def wave (i k : Fin 3) (a : ℝ) (y : ℂ) : H :=
  R (0,y) (cellValue hW X i k a a Ω)

theorem stationary (x : ℝ × ℂ) : R x Ω = Ω :=
  translation_vacuum hν hW g.tends _

theorem magnetic (i k : Fin 3) {a : ℝ} (ha : 0 < a) (y : ℂ) :
    wave hW X i k a y ∈ Set.range J := by
  have hw : cellValue hW X i k a a Ω ∈ Set.range J := by
    apply (J).isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto
      ((cell_limit hW X i k ha ha).eval_const Ω)
    let L := a/32
    have hL : 0 < L := by unfold L; positivity
    have hs : 16*L < a := by unfold L; linarith only [ha]
    filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with e he
    exact (transport_table g hW hn X.scales one_pos (Element.smooth_vacuum g hW c hn)
      (V := 1) (fun x => by rw [scale_one X.scales]; rfl)
      (scaled_ball X.templates i k he.1 (show 2*e < L by linarith only [he.2])) hL hs).1
  obtain ⟨u,hu⟩ := hw
  rw [wave,← hu,travel_apply,place,zero_smul,zero_add]
  exact ⟨_,(Axis.MagneticNet.j_shift c hν g.raw g.vanishing g.limit hn g.large hW
    g.speed g.scale y u).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion
end
