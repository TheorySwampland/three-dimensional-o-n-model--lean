module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Supply

/-! Transfer the exterior estimate of the template to the actual compensated high supply including its tuning and cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical NonGaussian Filter MeasureTheory
open Eliminate (Label low realize averaged)
open Equator.Rigid (normalizedKernel Measured)
open Letter.Packet.Field.Annulus.Symmetry (fixed sector fixedEigen)
open Mobius.Table (Outside)
open Mobius.Table.Power.Annular (kit)
open Coordinate (synth read dual)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High (Supply)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Height (control bijective)
variable {Q : FieldLaw 2} {Δ A P a b : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {r β j : ℕ}

namespace Template

variable {s : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c₀ : κ → Label a b →₀ ℝ} {d₀ : κ → Outside →₀ ℝ} {v : ℝ}
    (p : Template s e u y a b A β j c₀ d₀ v)

variable {d l q : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ l)]

local notation "B" => p.frame.ratio.val

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free (Estimate Prepared)
variable {ν : Collision.State} {hν : IsFreeBoundaryState betaChi ν} {S : LatticeFamily}
    {p₀ : RealTest}

def External (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p₀ : RealTest) : Prop :=
  1 ≤ p.frame.cost ∧ ∃ H t : ℝ, 1 ≤ H ∧ 0 ≤ t ∧ p.gain.a * t ≤ markPrice B ∧
    Estimate hν S p₀ Q Δ
      (kit e (averaged s.system s.orthogonal e c₀) (averaged s.system s.orthogonal e d₀))
      p.frame.protect B p.frame.cost H t

theorem supplied_external (C₀ : ℝ) (hx : p.External hν S p₀) (hP : 0 ≤ P) (h₀ : v * B^3 = B^d)
    (hB : 36 * B^d ≤ B^P) (hr : Range Q Δ l d) (hl : l ≤ P)
    (hu : 1/3 ≤ q) (hu' : q < 1/2) (hη : η.val ≤ 1/10) :
    ∃ X : Supply κ Q Δ l d q η,
      Nonempty (Transport p.result.valid p.result.bound p.gain X) ∧
      X.F.cost = max C₀ (p.gain.a * p.frame.cost) ∧ X.N = {p.tuning with normal := p.result.normal, vacuum := p.result.vacuum} ∧
      Prepared hν S p₀ X := by
  obtain ⟨hD,H,t,hH,ht,hm,he⟩ := hx
  let L := max C₀ (p.gain.a * p.frame.cost)
  have ha : p.gain.a ≤ L / p.frame.cost :=
    (le_div_iff₀ p.frame.cost_pos).mpr (le_max_right _ _)
  obtain ⟨X,J,hcost,hN,hx'⟩ := build_prepared s p.result.valid p.result.bound p.gain
    (p.ready hP h₀ hB hr hl) (p.placement q hu) hu hu' hη ha hD hH ht hm he
  exact ⟨X,J,hcost.trans (div_mul_cancel₀ L p.frame.cost_pos.ne'),hN,hx'⟩

end Template

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
