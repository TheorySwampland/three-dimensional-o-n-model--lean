module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sector.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Orbit.Stable
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The aligned preparations yield a magnetic cutoff once the
two magnetic vacuum gauges are identified. All characteristic
functions are evaluated on the prescribed realizing sequence. -/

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

open Thermal.Exclusion.Delete.Exterior (limits represented represented_near)
open Thermal.Exclusion.Wall.Separation.Distance (uniform)
open Selection.Threshold (band)
open Sample.Tilt (Supply Magnetic stable)

theorem magnetic_bound {Δ e : ℝ} {o : (F).E} {D' : Set ((F).E →L[ℝ] (F).E)}
    (hb : Bond.Recovers ν hS p₀) (hd : Bond.Detected Q Δ e)
    (hm : Magnetic hr hS R G Δ) (hv : Supply R G u o D') :
    band (F).heat e ≤ (F).magnetic := by
  refine c.cutoff A S g h I hI hr hν hS hp hU hW hs Y hplane hb hd fun i _ => ?_
  have hn := hr.strict.tendsto_atTop.mono_left hU
  have hh := regular S h I hI
  have ho := fiber_order h I hI (W.charge i)
  have hu (i : Label Γ) := fiber_terminal S g h I hI (W.charge i)
  have hf := Cross.Primary.forward Y hs hn hh hu c.motion c.adjoint i
  have hk := Cross.Primary.point_field Y hs hn hh hu c.motion c.adjoint i
  have hi := Cross.Turn.invariant hs Current.bounded_twist hn hh (c.motion i) ho
    (W.simple i) (hu i) (Y i).near hk (Y i).inner
  have hcmp := (hs.axis hn hf).compare hk Current.bounded_twist hn
  have hq := uniform hn ((Y i).near.averaged (Thermal.Exclusion.Delete.Exterior.lift hn))
    (represented_near (Y i).inner) (represented (Y i).outer) (hcmp.projected hn)
  have ht := Sample.Tilt.stable hr hS (Y i) hU hk hi hs hh hm hv hν hp (W.positive i).le (W.equal i) hq
  exact fun r f => (ht r f).mono_left (Cross.Ordered.refine_width hW)

end Correspondence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant
