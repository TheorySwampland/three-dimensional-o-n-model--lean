module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection.Drawing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection.Root

/-! The actual conditional column, followed by an interior gate,
prepares the corresponding product vector on the split reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum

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


open Positive.Disk.Split (Carries)

variable (e : Annulus.Exhaustion ρ ν μ π G a X Y)
    (c : Coordinates (P := P) hν hW (ht.mono_left hu) F j)
    (hj : Equator.Rigid.Special.Axis.Purity.Realizes
      (Equator.Rigid.Special.Axis.Dilation.Reality.plane hν (nested_le U hW) (ht.mono_left hu)) P j)
    {u s : ℕ → Reading} (hu' : u ∈ side ρ π G a U Y)
    {T : ℕ → State →L[ℝ] State}
    (hT : ∀ᶠ i in U, reduction hν W (Reading.multiplier u) i = T i)

include r hν hS ha hl hn hu hW ht he e c hj hu' hT

theorem preserves : Carries F (fun i v => T i v) := by
  rintro v ⟨x,hx⟩
  obtain ⟨y,hy⟩ := Projection.interior_fiber r hν hS ha hl hn hu hW ht he hj e hu' x
  refine ⟨y,realizes_congr (c.applies hy.symm hx) ?_⟩
  filter_upwards [hT] with i hi
  rw [hi]

theorem strong_product {w : ∀ i, Column (shell t X i (size b (M i)))}
    (hw : ∀ x v, Realizes F v x →
      Ultra.operator V (reset a X (X ∪ Y)ᶜ (Annulus.hole_ring X Y)) (J (j x)) = J (j x) →
        Realizes F (fun i => actual (hd i) (w i).project (v i)) x)
    (hs : s ∈ side ρ π G a U X) :
    ∃ (v : ℕ → State) (y : P.E), Member F v ∧
      Realizes F (fun i => T i (actual (hd i) (w i).project (v i))) y ∧
      J (j y) = pairVector V a X Y e.disjoint u s := by
  obtain ⟨x,hx⟩ := Projection.outside_fiber r hν hS ha hl hn hu hW ht he hj e hs
  obtain ⟨v,hv⟩ := Projection.represented c x
  obtain ⟨y,hy⟩ := Projection.interior_fiber r hν hS ha hl hn hu hW ht he hj e hu' x
  have hz := hw x v hv (by
    rw [hx]
    exact Projection.fixed_outside a (v₀) e.disjoint hs.1)
  refine ⟨v,y,⟨x,hv⟩,realizes_congr (c.applies hy.symm hz) ?_,?_⟩
  · filter_upwards [hT] with i hi
    rw [hi]
  rw [hy,hx,pairVector]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum
end
