module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.Conversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Certificate

/-! Retain the weak template at its original protection. Both the low absolute estimate and the high exterior estimate are on its actual undisturbed field. -/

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


open Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free (Rate)

def Rated (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p₀ : RealTest)
    (η : Wide) (χ : ℝ) : Prop :=
  1 ≤ p.frame.cost ∧ ∃ H t c : ℝ, 0 < c ∧ χ ≤ Pairing.exponent p.frame η c ∧
    Rate p.frame p.gain.a c p.frame.cost H t ∧
    Estimate hν S p₀ Q Δ
      (kit e (averaged s.system s.orthogonal e c₀) (averaged s.system s.orthogonal e d₀))
      p.frame.protect B p.frame.cost H t

theorem rated {κ' : Type} (F : Frame κ') {μ : Wide} {c' : ℝ}
    (hμ : 0 < μ.val) (hη : 0 < η.val) (hc : 0 < c') (h : p.External hν S p₀) :
    ∃ c ≥ c', p.Rated hν S p₀ η (Pairing.exponent F μ c) := by
  obtain ⟨hD,H,t,hH,ht,hm,he⟩ := h
  let d := max 1 (max p.frame.cost (p.gain.a*H))
  have hd : 0 < d := one_pos.trans_le (le_max_left _ _)
  have hb : max p.frame.cost (p.gain.a*H) ≤ Real.exp d :=
    (le_max_right _ _).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp d))
  obtain ⟨c,hc',ha⟩ := Pairing.exponent_under F p.frame hμ hη hc hd
  exact ⟨c,hc',hD,H,t,d,hd,ha,⟨zero_lt_one.trans_le p.gain.one,hd.le,
    (le_max_left _ _).trans hb,(le_max_right _ _).trans hb,ht,zero_le_one.trans hD,
    le_rfl,hm,zero_le_one.trans hH⟩,he⟩

end Template

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
