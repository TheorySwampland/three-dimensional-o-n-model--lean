module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sector.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Family

/-! Packing all positive unit-disk preparations into one family on the
chosen sequence of meshes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Threshold (Fiber level)
open Equator.Loop.Time.Light.Symmetry
open UniqueCFT.Geometry.Wedge (conjugate)
open UniqueCFT.Modular.Inclusion (StandardAt)
open Equator.Rigid.Special.Axis.MagneticNet.Charge
open scoped ComplexConjugate
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}

    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {j : E →ₗᵢ[ℂ] H}
open Thermal.Exclusion.Detection.Positive.Cross.Signed (Label Sector)
open Thermal.Exclusion.Detection.Positive

variable {Γ : Type} [AddCommGroup Γ] (A : Alphabet (stabilizer M j) Γ)
    (S : Stage M D P Ω J C l p) (g : Geometric D J C l)
    (h : Heated M D P C (unitRadial J l p) m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI
local notation "pχ" => piece h I hI

open Thermal.Exclusion.Detection.Mixing (Order)
open Thermal.Exclusion.Delete.Exterior (System)
open Filter

namespace Correspondence

variable {W : Sector (fiber h I hI) Γ} (c : Correspondence A S h I hI W)
    {ι : Type*} {u : Ultrafilter ι} {N : ι → ℕ} {R : Cross.Frame (fiber h I hI) (u : Filter ι)}
    {ω : (fiber h I hI).E} {b : ℝ} {k : ℕ}

local notation "G" => Physical.motion S h I hI

include c g

theorem family (a : Model M D Ω J (unitRadial J l p) m j)
    (ht : Current.BoundedTwist) (hs : System R G N k b) (hn : Tendsto N (u : Filter ι) atTop)
    (hd : Quarter.Reading (M (disc 1)) Ω J l p)
    (hg : Bright.Generates (M (disc 1)) P) (hω : V ω = Ω)
    {L : Cross.Requirement F (u : Filter ι) N}
    (hr : ∀ χ, Order F χ → ∀ X : (F).E →L[ℝ] (F).E, ‖X‖ ≤ 1 → (∀ x ∈ (F).positive, X x ∈ (F).positive) →
      X ∈ localized h I hI (M (disc 1)) → Cross.Model.Column R G ω χ L hn X) :
    Nonempty (W.Family (Cross.Ratio.frame R G) (fun _ => L)) := by
  have hΩ : ω ∈ (F).magnetic := by
    rw [value_magnetic,hω]
    exact a.span.fixed
  have ho (i) := fiber_order h I hI (W.charge i)
  refine Cross.Model.realize (Ω := ω) W hs hn (regular S h I hI) ht ho c.motion
    (fun i => fiber_terminal S g h I hI (W.charge i))
    (fun i => core_dense S h I hI hd hg hω ((F).ground (W.charge i))) ?_
  intro i v hv
  refine Cross.Block.prepare W hs.positive ho c.adjoint c.motion hΩ
    (c.exterior A S h I hI hs.positive ho a) (χ := W.charge i) ?_ i hv
  exact fun X hx => hr _ (ho i) X hx.1 hx.2.1 (localized_of_disk h I hI (S.past 1 one_pos) hx)

end Correspondence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant
