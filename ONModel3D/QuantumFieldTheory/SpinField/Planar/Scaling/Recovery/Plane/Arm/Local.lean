module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Generation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Protect.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Diagonal

/-! A bounded diagonal that maps the vacuum into the physical space reduces that space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Diagonal

open Critical Scaling Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open scoped Topology

open UniqueCFT.Entropy
open Scaling.Equator.Contact.Outer (sites)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Recover (pullback)
open Magnetic (op op_self)
open Hole (Reading)

variable {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "Ω" => origin hν (nested_le U hW) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hW) (ht.mono_left hu)

include hS ha hl hn he

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => Light.Plane.realize hν v₀ τ
local notation "H" => Hilbert hν v₀ τ

theorem restrict {D E : Set ℂ} (hD : Sweep.Window D) (hE : IsOpen E)
    (hb : Bornology.IsBounded E) (hDE : closure D ⊆ E)
    {b : ℕ → Reading} (hfit : ∀ i j, j ∈ (b i).s → j.1 ∈ sites t alignedPose D i)
    {x : H} (hx : op V b (P Ω) = P x) : Reduces P (N E) (op V b) := by
  let B := region V (Rows.patch (sites t alignedPose D)) (Rows.patch_fit v₀ _)
  have hm : op V b ∈ B :=
    ⟨Reading.multiplier b,Reading.multiplier_on b _ v₀ hfit,rfl⟩
  have hgen := Physical.generation hν hS ha hl hn hu hW ht he
  have hlocal : ∀ X ∈ B, pullback P X ∈ N E := by
    intro X hX
    obtain ⟨Y,hy,rfl⟩ := mem_region.mp hX
    rw [Light.Plane.realize_observe]
    exact hgen.mem hE
      ⟨closure D,hD.bounded.isCompact_closure,hDE,Eventually.of_forall fun p _ hp =>
        subset_closure ((Lower.Surface.fixed_test (t := t) hD p.1 p.2.1 _).mp hp)⟩ hy
  have hc : Dense {y : H | ∃ A ∈ (N E).commutant, y = A Ω} := by
    intro y
    refine closure_mono ?_ (Protect.dual_cyclic hν hW τ hb y)
    rintro _ ⟨A,rfl⟩
    exact ⟨A.val,A.property,rfl⟩
  refine Reduces.of_vacuum hc (op_self V b) ?_ ?_ hx (hlocal _ hm)
  · rw [VonNeumannAlgebra.commutant_commutant]
    exact hlocal _ hm
  · rw [VonNeumannAlgebra.commutant_commutant]
    exact hlocal _ (B.mul_mem hm hm)

theorem member {D : Set ℂ} (hD : Sweep.Window D)
    {b : ℕ → Reading} (hfit : ∀ i k, k ∈ (b i).s → k.1 ∈ sites t alignedPose D i)
    (j : space μ →ₗᵢ[ℂ] H) (hj : j (vacuum μ) = Ω)
    (h : ∀ x, ∃ y, op V b (P (j x)) = P (j y)) :
    pullback P (op V b) ∈ generators P N j := by
  obtain ⟨u,hu'⟩ := h (vacuum μ)
  rw [hj] at hu'
  let E := Metric.thickening 1 (closure D)
  have ho : IsOpen E := Metric.isOpen_thickening
  have hb : Bornology.IsBounded E := hD.bounded.closure.thickening
  have hd : closure D ⊆ E := Metric.self_subset_thickening zero_lt_one _
  refine ⟨E,ho,hb,b,restrict hν hS ha hl hn hu hW ht he hD ho hb hd hfit hu',rfl,?_⟩
  intro x
  obtain ⟨y,hy⟩ := h x
  exact ⟨y,pullback_vector hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Diagonal
end
