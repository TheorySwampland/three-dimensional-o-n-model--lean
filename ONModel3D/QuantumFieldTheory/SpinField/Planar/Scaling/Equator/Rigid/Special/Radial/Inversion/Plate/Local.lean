module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Plate.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Physical

/-! On the physical grid a small annular vacuum vector tests the
quadratic plate. Both operators use the original column and net. -/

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


open Critical.Interaction
open Axis.Purity.Insert (germ germ_local germ_real)
open WallFilter.Plane (Annular opposite)
open Equator.Loop.Time.Light.Plane (localNet)

variable {g} (hc : Conformal (Equator.Magnetic.kernel g.Q) X.Δ)

local notation "G₀" => Planar.Recovery.Plane.Physical.ground hν g.raw g.vanishing g.limit hn
  g.large hW g.speed g.scale
local notation "L₀" => scaling d.speed
local notation "U₀" => time R

include hc

set_option maxHeartbeats 900000 in
theorem identity : Plate.Identity (l := L₀) G₀ V (germ hW X) := by
  refine ⟨WallFilter.Plane.physical c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale d,
    travel_shift _,plane_commute hν hW g.tends,plane_clock hν hW g.tends,
    plane_symm hν hW g.tends,germ_real hW X,?_,?_,?_,?_⟩
  · intro r A z v hr hA hz hv y hy
    have hplane (D : Set ℂ) (ho : IsOpen D) :
        UniqueCFT.Entropy.Pulse.planeNet (G₀).net D = localNet hν (nested_le U hW) g.tends D :=
      (Axis.Trace.actual_grid hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale).plane ho
    exact Trace.far (germ hW X) (travel_shift _) (plane_commute hν hW g.tends)
      (plane_clock hν hW g.tends) (plane_symm hν hW g.tends) (germ_local hW X) (germ_real hW X)
      (space_regions d.space hplane) hz hv hA hr le_rfl 0 (0,y) hy
      (by simp only [abs_zero]; exact (div_pos hr (by norm_num)).le)
  · intro b A z v hb hA hz hv y hy
    exact Trace.disk hW hn X d.space hb hA hz hv 0 (0,y) hy
      (by simp only [abs_zero]; exact (div_pos hb (by norm_num)).le)
  · intro b A z hb hA hz
    exact Trace.time_plate hW c hn X hc d.kinematics d.disks d.rays d.space d.speed hb le_rfl hA hz
  · intro v y hv hi hy
    exact Inversion.trace c hn hW d X hv hi hy

set_option maxHeartbeats 900000 in
theorem local_plate {r b q d₁ b' : ℝ} {A B : H →L[ℂ] H}
    (hr : 0 < r) (hb : 0 < b) (hq : r ≤ q) (hA : Annular G₀ U₀ V L₀ r b A)
    (hd : 0 < d₁) (hb' : 0 < b') (hsmall : d₁ ≤ 1/(256*b))
    (hB : Annular G₀ U₀ V L₀ d₁ b' B) :
    (∫ y, (plateAt q y * ‖y‖^2) • Trace.jump (germ hW X) (B Ω) A Ω 0 y) =
      ⟪B Ω,energy (opposite U₀ V) (A Ω)⟫_ℂ :=
  (identity c hn hW d X hc).formula hr hb hq hA hd hb' hsmall hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion
end
