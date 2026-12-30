module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Row.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale.Window
import Mathlib.Tactic.Linarith

/-! Place the conditional columns on the prescribed sequence of
squares. Both the core and the control ring fit there eventually. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Wave (rest)
open Equator.Loop.Time.Light.Plane (nested nested_le Hilbert realize origin localNet)
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Planar.Recovery
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Arm
open Planar.Recovery.Plane.Arm.Product.Reset
open Planar.Recovery.Plane.Arm.Law (root bits reference Words)
open Planar.Recovery.Plane.Arm.Collar (pairVector Reads predicted)
open Planar.Recovery.Plane.Hole (Reading)
open scoped Classical Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {X Y : Set ℂ}

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "J" => Equator.Loop.Time.Light.Plane.realize hν v₀ τ
local notation "Ω" => Equator.Loop.Time.Light.Plane.origin hν v₀ τ

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Positive.Cross.Plane (State)
open Positive.Disk.Cone (Realizes Member)
open Positive.Disk.Split (Mask Column actual)
open Thermal.Exclusion.Detection.Positive (size)
open Scale (shell)

variable {P : Fiber} {F : Frame P (U : Filter ℕ)}
    {j : P.E → Hilbert hν (nested_le U hW) (ht.mono_left hu)}
    {M : ℕ → ℕ} {b : ℝ} {o : P.E}
    (hM : Tendsto (fun i => (M i : ℝ) / Real.exp (t i)) U (𝓝 1))
    (hb : 0 < b) (hd : ∀ i, 1 ≤ size b (M i))

local notation "Θ" => Equator.Rigid.Special.Axis.Dilation.Reality.plane hν v₀ τ


omit [IsProbabilityMeasure ρ] in
include hu ht he hM hb in
theorem fit (e : Layout.Drawing ρ ν μ π G a b X Y) :
    ∀ᶠ i in U, Sample.Fits a Yᶜ i (size b (M i)) := by
  filter_upwards [Scale.near (τ) hM hb (show 15*b/8 < 2*b by linarith)] with i hi v hv
  apply (Sample.window_iff _).mpr
  have h := Layout.axis.mp (e.bound hv)
  rw [← Sample.point he] at h
  exact hi _ h.1.le h.2.le

variable [TopologicalSpace.SeparableSpace (Hilbert hν (nested_le U hW) (ht.mono_left hu))]

include r hν hS ha hl hn hu hW ht he hM hb in
theorem columns (e : Layout.Drawing ρ ν μ π G a b X Y)
    (c : Coordinates (P := P) hν hW (τ) F j)
    (hj : Equator.Rigid.Special.Axis.Purity.Realizes (Θ) P j)
    (hp : ∀ x ∈ P.positive, j x ∈ Thermal.Dose.Transport.Physical.upper hν hW (τ))
    (ho : j o = Ω) :
    ∃ u : ∀ i, Column (shell t X i (size b (M i))), Witness F hd u ∧
      ∀ x v, Realizes F v x →
        Ultra.operator V (reset a X (X ∪ Y)ᶜ (Annulus.hole_ring X Y)) (J (j x)) = J (j x) →
          Realizes F (fun i => actual (hd i) (u i).project (v i)) x := by
  obtain ⟨⟨y,hy,_,hs⟩,hr⟩ := Reference.projection r hν hS ha hl hn hu hW ht he e
  rw [← ho] at hy
  refine witness hu c hj hp ho (Annulus.hole_ring X Y) hr hy hs ?_
  filter_upwards [fit hu ht he hM hb e] with i hi
  exact Sample.weak_column (Z := (X ∪ Y)ᶜ) hν hW (hd i) he
    (fun v hv => hi v (Set.disjoint_left.mp e.exhaust.disjoint hv))
    (fun v hv => hi v (fun h => hv (Or.inr h))) (Annulus.hole_ring X Y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection
end
