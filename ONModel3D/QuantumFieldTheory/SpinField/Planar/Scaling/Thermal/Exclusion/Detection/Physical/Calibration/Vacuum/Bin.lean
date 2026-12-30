module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection.Drawing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Gate.Action

/-! Number the angular cells on every square. Along the physical
mesh, the cells give precisely the prescribed readings. -/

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


open Positive.Disk.Gibbs (Bin)
open Thermal.Exclusion.Detection.Positive (size)
open Scale (shell)

variable {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun i => (M i : ℝ) / Real.exp (t i)) U (𝓝 1)) (hb : 0 < b)

omit [IsProbabilityMeasure ρ] in
include hu ht he hM hb hW in
theorem bins (e : Layout.Drawing ρ ν μ π G a b X Y) {m : ℕ} {u : Fin m → ℕ → Reading}
    (hp : ∀ᶠ i in U, Partition (fun k => u k i)) (hu' : ∀ k, u k ∈ side ρ π G a U Y) :
    ∃ B : ∀ i, Bin (shell t X i (size b (M i))) (Fin m),
      ∀ k, ∀ᶠ i in U, reduction hν W (Reading.multiplier (u k)) i = (B i).operator k := by
  let D (i : ℕ) := shell t X i (size b (M i))
  let Good (i : ℕ) (B : Bin (D i) (Fin m)) :=
    ∀ k, reduction hν W (Reading.multiplier (u k)) i = B.operator k
  have h : ∀ᶠ i in U, ∃ B, Good i B := by
    filter_upwards [hp,Projection.fit hu ht he hM hb e,eventually_all.mpr fun k => (hu' k).1]
      with i hi hf hs
    refine Gate.bin_action hν hW (D i) (u := u) (i := i) hi fun k p hq => ?_
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    exact (Sample.window_iff _).mp (hf _ (hs k x hx))
  obtain ⟨i,hi⟩ := hp.exists
  obtain ⟨k,_⟩ := hi (fun _ => false)
  let fallback (i : ℕ) : Bin (D i) (Fin m) :=
    ⟨fun _ => k,fun j => by by_cases h : k = j <;> simp [h]⟩
  let B (i : ℕ) := if hi : ∃ B, Good i B then hi.choose else fallback i
  refine ⟨B,fun j => ?_⟩
  filter_upwards [h] with i hi
  rw [show B i = hi.choose from dite_eq_left hi]
  exact hi.choose_spec j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum
end
