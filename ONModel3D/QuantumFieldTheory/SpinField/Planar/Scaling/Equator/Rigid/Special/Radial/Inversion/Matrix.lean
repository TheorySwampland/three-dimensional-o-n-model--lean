module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Estimate
import Mathlib.Tactic.Linarith

/-! The nine positive-time matrix elements, tested on smooth
packets with disjoint supports in the open future. -/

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
local notation "V" => inverse (inversion d.speed) Θ (scaling d.speed) 0
local notation "R" => travel (translation hν hW g.tends)
local notation "hm₀" => common hν g.raw g.vanishing g.limit hn


open Axis.Purity.Insert.Vacuum (packet factor)
open Axis.Purity.Insert.Rotation (cellValue cell_limit)
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled_ball)
open Element (Admissible)
open FirstZero.Ball (integrate)
open QFTInfra.Foundation

variable {n : ℕ} {f : Fin n → RealTest} {a : ℝ}

theorem position_zero (a : ℝ) (z : ℂ) : position a z 0 = a := by
  simp only [position,Pi.add_apply,Element.clockPoint_zero,show Element.planePoint z 0 = 0 by rfl,add_zero]

theorem matrix (l : Fin n → Fin 2) (hf : Admissible f)
    (i k : Fin 3) (ha : 0 < a) (z : ℂ) :
    ⟪J (project g.Q (packet g l f)),wave hW X i k a z⟫_ℂ =
      ((Axis.Purity.Insert.Vacuum.factor g.Q n * integrate (component X l (position a z) i k) f : ℝ) : ℂ) := by
  let A (B : H →L[ℂ] H) := ⟪J (project g.Q (packet g l f)),R (0,z) (B Ω)⟫_ℂ
  have hA : Continuous A := continuous_const.inner ((R (0,z)).continuous.comp
    (continuous_id.clm_apply continuous_const))
  have h₁ := (hA.tendsto _).comp (cell_limit hW X i k ha ha)
  have h₂ := (stress_limit X hf (show 0 < position a z 0 by rwa [position_zero]) l i k).const_mul
    (Axis.Purity.Insert.Vacuum.factor g.Q n)
  refine tendsto_nhds_unique (h₁.congr' ?_) ((Complex.continuous_ofReal.tendsto _).comp h₂)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < a/64 by positivity)] with e he
  exact pair g c hn hW l hf (by positivity : (0:ℝ) ≤ a/32)
    (scaled_ball X.templates i k he.1 (show 2*e < a/32 by linarith only [he.2]))
    (by linarith only [ha]) z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion
end
