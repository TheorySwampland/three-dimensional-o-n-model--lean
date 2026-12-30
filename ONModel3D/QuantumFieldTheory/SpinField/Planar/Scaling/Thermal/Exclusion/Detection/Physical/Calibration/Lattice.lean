module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Bin.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Split

/-! A local order-preserving contraction has a signed lattice disk
at every positive radius. The frame and all the trial states are
prescribed before choosing the disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time.Light.Plane (nested_le Hilbert localNet origin)
open Equator.Plane.Bridge (Config)
open Equator.Rigid.Special.Axis.Dilation.Reality (plane)
open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Positive.Cross.Plane (State)
open Positive.Disk (Lattice size_pos)
open Positive.Disk.Cone (Realizes Member)
open Thermal.Exclusion.Detection.Positive (size)
open scoped Topology

variable {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {M : ℕ → ℕ} (hM : Tendsto (fun i => (M i : ℝ) / Real.exp (t i)) U (𝓝 1))
    (hpos : ∀ i, 0 < M i)

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "Ω" => origin hν v₀ τ
local notation "H" => Hilbert hν v₀ τ
local notation "Θ" => plane hν v₀ τ
local notation "N" => localNet hν v₀ τ

variable {P : Fiber} [CompleteSpace P.E] {F : Frame P (U : Filter ℕ)}
    {j : P.E → Hilbert hν (nested_le U hW) (ht.mono_left hu)}
    {χ : P.Charge} {o : P.E} {b : ℝ}

include hν hS ha hl hn hu hW ht he hM hpos in
theorem lattice (hχ : Mixing.Order P χ) (hF : Mixing.PositivePlane F)
    (c : Coordinates (P := P) hν hW (τ) F j)
    (hj : Equator.Rigid.Special.Axis.Purity.Realizes (Θ) P j)
    (ho : j o = Ω) (hp : ∀ x ∈ P.positive, j x ∈ Thermal.Dose.Transport.Physical.upper hν hW (τ))
    (hb : 0 < b) {B : H →L[ℂ] H} (hB : B ∈ N (Metric.ball 0 b))
    {A : P.E →L[ℝ] P.E} (hA : ‖A‖ ≤ 1) (hcone : ∀ x ∈ P.positive, A x ∈ P.positive)
    (hact : ∀ x, j (A x) = B (j x))
    {v : ℕ → ℕ → State} (hv : ∀ i, v 0 i = Positive.Disk.origin) (hm : ∀ k, Member F (v k)) :
    ∃ t : Lattice U M b P χ, t.frame = F ∧ Realizes t.frame (fun _ => Positive.Disk.origin) o ∧
      t.action = A ∧ t.state = v := by
  let : TopologicalSpace.SeparableSpace H :=
    Planar.Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht he
  obtain ⟨ρ,_,π,G,r⟩ := Planar.Recovery.Plane.exists_realization hS hl
  obtain ⟨X,Y,e⟩ := Layout.exists_drawing r hν hS ha hl hn hW ht he hb
  have hd : ∀ i, 1 ≤ size b (M i) := fun i => size_pos hb (hpos i)
  obtain ⟨Z,hZ⟩ := c.interior hM hb hd hj e.contains hA hcone hB hact
  have ht' := c.exterior hM hb hd hj ho
    (Planar.Recovery.Plane.Physical.cyclic hν hS ha hl hn hu hW ht he _
      Metric.isOpen_ball (Metric.nonempty_ball.mpr hb))
  obtain ⟨u,hw,h⟩ := Projection.columns r hν hS ha hl hn hu hW ht he hM hb hd e c hj hp ho
  have hs := Vacuum.spans r hν hS ha hl hn hu hW ht he hM hb hd e c hj ho (w := u) h
  obtain ⟨x,hx,hx'⟩ := hw.reference
  exact ⟨⟨hd,fun i => Scale.shell t X i (size b (M i)),Z,v,hv,F,hF,hχ,hm,
      fun _ => ht'.remote,A,hZ,u,.of_forall hw.nonnegative,x,hx,hx',hs.refines hw hZ⟩,
    rfl,c.vacuum ho,rfl,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration
end
