module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Physical

/-! A physical unit disk supplies the signed lattice action at all
positive dilation factors, with a separately prescribed state list
on each dilated frame. -/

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

open UniqueCFT.Geometry.Wedge (Motion Flow)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Equator.Rigid.Special.Axis.Purity (frame frame_lift)
open Thermal.Dose.Transport.Physical
  (Stage Heated Geometric unitRadial disc fiber value value_positive motion localized
    realizes frame_positive)

include hν hS ha hl hn hu hW ht he hM hpos in
theorem dilated {D : VonNeumannAlgebra H} {J : Conjugation H} {l : Flow (Motion H)}
    {p : ℝ → H →L[ℂ] H} {m : H →L[ℂ] H}
    (s : Stage N D (Thermal.Dose.Transport.Physical.upper hν hW (τ)) Ω J (Θ) l p) (g : Geometric D J (Θ) l)
    (h : Heated N D (Thermal.Dose.Transport.Physical.upper hν hW (τ)) (Θ) (unitRadial J l p) m)
    (I : Submodule ℂ H) (hI : IsClosed (I : Set H))
    {o : (fiber h I hI).E} (ho : value h I hI o = Ω) :
    Positive.Disk.Slit.Prepared (frame hν hW (τ) (realizes hν hu hW ht h I hI)) (motion s h I hI) M o
      (localized h I hI (N (disc 1))) := by
  intro χ hχ T hT b hb v hv hm
  let L := motion s h I hI
  have hr := realizes hν hu hW ht h I hI
  have hc : Coordinates (P := fiber h I hI) hν hW (τ) (frame hν hW (τ) hr) (value h I hI) :=
    ⟨hr.fixed,frame_lift hν hW (τ) hr⟩
  have hp := Scale.positive s h I hI g b
  have hf := Scale.scaled_positive L hb (Thermal.Dose.Transport.Physical.frame_positive hν hu hW ht h I hI) hp
  obtain ⟨B,hB,hact⟩ := Scale.disk s h I hI hb hT.2.2
  exact lattice hν hS ha hl hn hu hW ht he hM hpos hχ hf
    (Scale.scaled_coordinates L hb hc) (Scale.scaled_real L hb hr) (Scale.vacuum s h I hI ho b)
    (fun x hx => (value_positive h I hI _).mp (hp x hx)) hb hB hT.1 hT.2.1 hact hv hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration
end
