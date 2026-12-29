module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action

/-! The vacuum orbit of bounded local diagonals is exactly the embedded magnetic subspace. -/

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
open Recovery.Plane.Embedding (j j_vacuum)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Recovery.Separation.Transfer (Square)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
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
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net P N J

theorem lift {D : Set ℂ} (hD : Sweep.Window D) {b : ℕ → Reading}
    (hfit : ∀ i k, k ∈ (b i).s → k.1 ∈ sites t alignedPose D i)
    {g : Field 2 → ℝ} (hg : Measurable[zeroRecord] g) (bg : ∀ φ, |g φ| ≤ 1)
    (hs : Square ρ (fun i ξ => (b i).value (π i ξ)) (g ∘ G)) :
    pullback P (op V b) ∈ D₀ ∧
    ∀ x, pullback P (op V b) (J x) = J (Sheet.multiplier μ g hg bg x) := by
  have h := action r hν hS ha hl hn hu v₀ ht he b g hg bg hs
  refine ⟨mem_net (member hν hS ha hl hn hu hW ht he hD hfit J
    (j_vacuum r hν hS ha hl hn hu v₀ ht he) (fun x => ⟨_,h x⟩)),?_⟩
  exact fun x => pullback_vector (h x)

theorem span : closure (range fun A : D₀ => A.val Ω) = range J := by
  have hj := j_vacuum r hν hS ha hl hn hu v₀ ht he
  refine Subset.antisymm (orbit_le ⟨vacuum μ,hj⟩) (reach D₀ J ?_)
  intro f hf bf ε hε
  have hi := Sheet.Exchange.expands_of_strip r hν hS ha hl hn hW ht he
    (fun _ h => Light.Slab.Band.estimate.strip hν hW (ht.mono_left h))
  obtain ⟨D,g,b,hD,_,hg,bg,hd,hfit,hs⟩ :=
    Scaling.Recovery.Plane.Arm.Exhaust.approximate r hν hS ha hl hn hu hi he hf bf hε
  obtain ⟨hm,haction⟩ := lift r hν hS ha hl hn hu hW ht he hD hfit hg bg hs
  refine ⟨g,hg,bg,⟨_,hm⟩,hd,?_⟩
  rw [← hj]
  exact haction (vacuum μ)

theorem magnetic_of_approximates (h : Scaling.Recovery.Plane.Arm.Cyclic.Approximates D₀) :
    Light.Symmetry.Magnetic Ω N J D₀ :=
  ⟨Scaling.Recovery.Plane.Arm.Cyclic.commutant_eq D₀ abelian h,
    fun _ hX => localize hX,span r hν hS ha hl hn hu hW ht he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Diagonal
end
