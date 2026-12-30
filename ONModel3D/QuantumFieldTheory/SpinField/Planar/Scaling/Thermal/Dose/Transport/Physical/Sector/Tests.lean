module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sector.Correspondence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ordered.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Refined
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! One family yields the wall tests for all physical bottoms through three,
and yields refined tests at every sampled bottom. -/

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

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Uniqueness (Realizes Checks)
open Thermal.Exclusion.Delete.Exterior (System)
open Thermal.Dose.Recovery (Refined)

namespace Correspondence

variable [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    {W : Sector (fiber h I hI) Γ} (c : Correspondence A S h I hI W)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {D₀ : LatticeFamily} {p₀ : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {U W₀ : Ultrafilter ℕ}
    {R : Cross.Frame (fiber h I hI) (U : Filter ℕ)}
    {L : Label Γ → Cross.Requirement (fiber h I hI) (U : Filter ℕ) u}
    {b : ℝ} {k : ℕ}

local notation "G" => Physical.motion S h I hI

variable (hr : Realizes ν D₀ p₀ u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField D₀) (hp : p₀ ≠ 0)
    (hU : (U : Filter ℕ) ≤ atTop) (hW : (W₀ : Filter ℕ) ≤ atTop)
    (hs : System R (Physical.motion S h I hI) u k b) (Y : W.Family (Cross.Ratio.frame R (Physical.motion S h I hI)) L)
    (hplane : ∀ i, W.Cuts (j := id) Y i hr (Cross.Ordered.inside U W₀))

include c g hr hν hS hp hU hW hs Y hplane

theorem checks (hb : Bond.Recovers ν hS p₀)
    (hf : ∃ n C, 0 < C ∧ Dose.Transport.Flow ν n C) :
    Checks ν D₀ p₀ Q F := by
  obtain ⟨_,_,hC,hF⟩ := hf
  rintro _ ⟨χ,rfl⟩ hd
  obtain ⟨i,rfl⟩ := c.onto χ
  exact ⟨u,hr,Cross.Ordered.wall_of_cuts (j := id) hr hν hS hp (tendsto_id.mono_left hU) hW
    (hplane i) hs (regular S h I hI) (fiber_order h I hI (W.charge i)) c.motion c.adjoint
    (fun j => fiber_terminal S g h I hI (W.charge j)) hb hC hF hd⟩

theorem refined {Δ e : ℝ}
    (hz : ∀ i, (F).bottom (W.charge i) ≤ e →
      Cross.Phase.Samples (j := id) hr R G ((F).ground (W.charge i)) (Y i).K ((F).bottom (W.charge i)) Δ) :
    ∀ χ, (F).bottom χ ≤ e → Refined hr Δ ((F).bottom χ) := by
  intro χ hd
  obtain ⟨i,rfl⟩ := c.onto χ
  exact (Cross.Ordered.charged_of_cuts (j := id) hr hν hS hp (tendsto_id.mono_left hU) hW
    (hplane i) hs (regular S h I hI) (fiber_order h I hI (W.charge i)) c.motion c.adjoint
    (fun j => fiber_terminal S g h I hI (W.charge j)) (hz i hd)).refined hν hS hp Current.bounded_twist

end Correspondence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant
