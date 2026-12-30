module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Generation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Compression

/-! On any open bounded region of the physical plane, the cone-preserving
operators in the region generate its von Neumann algebra. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright

open Equator.Loop.Time.Light Equator.Contact.Outer.Multiply
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config)
open Equator.Loop.Time.Light.Plane (nested nested_le realize Hilbert)
open Equator.Loop.Time.Light.Recover (pullback pullback_inner)
open MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

open Critical UniqueCFT.Entropy Equator.Contact.Outer Equator.Loop.Time
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Contact.Interior (Expands)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {X : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π X (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "V" => nested U W
local notation "Ω" => Light.Plane.origin hν v₀ τ
local notation "𝓗" => Hilbert hν v₀ τ
local notation "i₀" => realize hν v₀ τ
local notation "P₀" => Physical.upper hν hW τ
local notation "N" => Light.Plane.localNet hν v₀ τ
local notation "K₀" => Light.Plane.compactNet hν v₀ τ

variable {M R : VonNeumannAlgebra (Light.Plane.Hilbert hν (nested_le U hW) (ht.mono_left hu))} {X₀ Y₀ : Set ℂ}

def Generates {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (A : VonNeumannAlgebra L) (P : Set L) : Prop :=
  ∀ M : VonNeumannAlgebra L, (∀ B ∈ A, (∀ x ∈ P, B x ∈ P) → B ∈ M) → A ≤ M

include r hS ha hl hn he in
set_option maxHeartbeats 1100000 in
theorem positive_generates (F : Board (H := 𝓗) N R P₀ X₀ Y₀)
    {E : Set ℂ} (ho : IsOpen E) (hb : Bornology.IsBounded E) : Generates (N E) P₀ := by
  intro L hm
  have hi := Planar.Recovery.Plane.Sheet.Exchange.expands_of_strip r hν hS ha hl hn hW ht he
    (fun _ hi => Light.Slab.Band.estimate.strip hν hW (ht.mono_left hi))
  have hsep : ∀ A ∈ K₀ E, A Ω = 0 → A = 0 := fun _ => Planar.Recovery.Plane.Protect.bounded hν hW τ hb
  have heq := (Planar.Recovery.Plane.Physical.generation hν hS ha hl hn hu hW ht he).eq ho
  rw [← heq]
  apply (Light.Plane.compactNet_le hν v₀ τ).mpr
  intro P Z hP hZ
  obtain ⟨K,hK,hs,hpk⟩ := hP
  obtain ⟨g⟩ := Grid.Parameter.exists_collar hK ho hs
  obtain ⟨w,hw,hreg⟩ := g.exists_regular μ zero_lt_one
  have hA := g.A_window w
  have hB := g.B_window w
  have hD := g.D_window w
  have hAB : g.A w ⊆ g.B w :=
    ((subset_closure.trans (g.nested w).2.1).trans subset_closure).trans
      ((g.nested w).2.2.1.trans interior_subset)
  have hq := sites_mono hB hAB t alignedPose
  have hz : Wave.On V (Rows.patch (sites t alignedPose (g.A w))) Z := by
    refine hZ.mono ?_ (Rows.patch_fit v₀ _)
    filter_upwards [hpk] with p hp
    apply Equator.Plane.block_mono le_rfl
    intro x hx
    exact (Lower.Surface.fixed_test (t := t) hA p.1 p.2.1 x).mpr
      (interior_subset ((g.nested w).1 (hp x hx)))
  rw [← Light.Plane.realize_observe]
  exact coefficient_mem r hν hS ha hl hn hu hW ht he F hi hB hD
    (g.D_open w) (g.nested w).2.2.2.1 ho (g.nested w).2.2.2.2 heq hsep hm
    (g.tracks r hν hS ha hl hn ht he hi hw hreg (.inl 0)) hq
    (g.coefficients r hν hS ha hl hn hu v₀ ht he hi hw hreg hq) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright
end
