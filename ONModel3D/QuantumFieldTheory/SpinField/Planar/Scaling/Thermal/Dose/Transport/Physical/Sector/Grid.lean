module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sector.Tests
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sector.FromClear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Singlet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Uniform annular separation for the aligned preparation suffices
for all wall tests. Dilation of its characteristic functions gives
the separate cutoff needed to prove the thermal flow. -/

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

variable {W : Sector (fiber h I hI) Γ} (c : Correspondence A S h I hI W)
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
    (hplane : ∀ i, W.Cleared (j := id) Y i hr (Cross.Ordered.inside U W₀))

include c g hr hν hS hp hU hW hs Y hplane

theorem checks_clear (hb : Bond.Recovers ν hS p₀)
    (hf : ∃ n C, 0 < C ∧ Dose.Transport.Flow ν n C) :
    Checks ν D₀ p₀ Q F := by
  obtain ⟨_,_,hC,hF⟩ := hf
  rintro _ ⟨χ,rfl⟩ hd
  obtain ⟨i,rfl⟩ := c.onto χ
  exact ⟨u,hr,Cross.Ordered.wall_of_clear (j := id) hr hν hS hp (tendsto_id.mono_left hU) hW
    (hplane i) hs (regular S h I hI) (fiber_order h I hI (W.charge i)) c.motion c.adjoint
    (fun j => fiber_terminal S g h I hI (W.charge j)) hb hC hF hd⟩

open Thermal.Exclusion.Delete.Exterior (limits)
open Thermal.Exclusion.Detection.Mixing (averaged)
open Selection.Threshold (band)

theorem cutoff {Δ e : ℝ} (hb : Bond.Recovers ν hS p₀) (hd : Bond.Detected Q Δ e)
    (hz : ∀ i, (F).bottom (W.charge i) ≤ e →
      Thermal.Dose.Uniform.Stable hr (fun z : ℝ × ℕ × ℕ => z.2.2)
        (fun z => averaged ((Y i).Q z)) (limits (U : Filter ℕ) (W₀ : Filter ℕ)) Δ) :
    band (F).heat e ≤ (F).magnetic := by
  apply Thermal.Dose.Mirror.band_le_magnetic
  intro χ
  obtain ⟨i,rfl⟩ := c.onto χ
  refine lt_of_not_ge fun hlow => ?_
  have hq := Cross.Ordered.charged_of_clear (j := id) hr hν hS hp (tendsto_id.mono_left hU) hW
    (hplane i) hs (regular S h I hI) (fiber_order h I hI (W.charge i)) c.motion c.adjoint
    (fun j => fiber_terminal S g h I hI (W.charge j)) (hz i hlow)
  exact hlow.not_gt (hq.excludes hν hp hb Current.bounded_twist hd)

end Correspondence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant
