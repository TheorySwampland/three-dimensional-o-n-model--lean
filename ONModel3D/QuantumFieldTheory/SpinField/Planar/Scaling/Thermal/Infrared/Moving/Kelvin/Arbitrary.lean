module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Smear.Arbitrary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Smear.Transfer

/-! Transfer the angular test on an iterated limit, where the outer
filter need not have a countable basis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress.Multiple.Expansion.Window (Valid kelvin)
open Uniqueness.Rank.Radial Angular
open Angular.Lattice (Angle)
open Angular.Response (domain cost)
open Planar.Recovery.Layer.Match.Sphere (unit)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {n : ℕ}
    {K : Critical.Interaction.Kernel 2} {Δ : ℝ} {D : Set (Point 2)}
    {a b : ι → Spacing} {x : Dose.Leg.Magnetic K Δ}

theorem probed_any (hK : Dose.Leg.Geometry K Δ)
    (ha : Tendsto (fun i => (a i).val) l (𝓝 0))
    (E : ι → Angle →L[ℝ] ℝ) (q : Fin n → Bool)
    (hD : IsCompact D) (hd : ∀ z ∈ D, z ≠ 0 ∧ radius z < 1)
    (hmark : ∃ M : ℝ, ∀ᶠ i in l,
      let F := fun z => E i (Response.mark Δ unit (a i) (b i) q z)
      MemLp F 2 (domain D n) ∧ cost (domain D n) F ≤ M)
    (hcost : ∀ U : Set (Point 2), IsCompact U → (∀ y ∈ U, (1/2 : ℝ) < ‖y‖) →
      ∃ M : ℝ, ∀ᶠ i in l,
        MemLp (fun y => E i (plain (a i) (b i) q y)) 2 (domain U n) ∧
        cost (domain U n) (fun y => E i (plain (a i) (b i) q y)) ≤ M)
    (ht : ∀ g : Fin n → RealTest, Valid g →
      Tendsto (fun i => E i (smear (a i) (b i) q (kelvin (Δ/2) ∘ g))) l
        (𝓝 (∫ z, Response.moment x q z * Response.tensor g z))) :
    Response.Probed l D (interior D)
      (fun i z => E i (Response.mark Δ unit (a i) (b i) q z)) (Response.moment x q) := by
  refine ⟨hD,isOpen_interior,Mean.moment_continuous hK hd x q,hmark,?_⟩
  intro g hg
  have hs (j : Fin n) (z : Point 2) (hz : z ∈ tsupport ⇑(g j)) : z ∈ D :=
    interior_subset (hg.inside j hz)
  have hv : Valid g := ⟨hg.compact,fun j z hz => hd z (hs j z hz),hg.separated⟩
  have he (F : Config 2 n → ℝ) :
      (∫ z, F z * Response.tensor g z ∂domain D n) = ∫ z, F z * Response.tensor g z :=
    integral_domain (g := g) id hs F
  rw [he]
  exact (transfer_any ha E q hv hcost (ht g hv)).congr fun i => (he _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin
end
