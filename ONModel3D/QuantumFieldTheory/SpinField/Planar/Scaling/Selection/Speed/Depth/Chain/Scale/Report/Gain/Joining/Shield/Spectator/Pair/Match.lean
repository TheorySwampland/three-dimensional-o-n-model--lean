module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pair.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Prepare

/-! An identical aligned unit fixes the book, both ends and the gain. Each template receives its own estimate at its own protection level. -/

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
open ContinuousLinearMap (adjoint)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High (realize_frames)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Height (Lift control)

variable {Q : FieldLaw 2} {Δ A P a b : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {r β j : ℕ}

namespace Template

variable {s : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c₀ : κ → Label a b →₀ ℝ} {d₀ : κ → Outside →₀ ℝ} {v : ℝ}
    (p : Template s e u y a b A β j c₀ d₀ v)


variable {U H r₀ C : ℝ} {n : ℕ}
    {ν : Collision.State} {hν : IsFreeBoundaryState betaChi ν}
    {S : LatticeFamily} {f : RealTest}

theorem matched (t : Template s e u y a b U β j c₀ d₀ v)
    (hp : p.frame.ends.unit.val = (Slot.scale p.frame n).val)
    (ht : t.frame.ends.unit.val = (Slot.scale t.frame n).val) :
    t.book = p.book ∧ t.frame.ends = p.frame.ends ∧ t.gain.a = p.gain.a := by
  have hu : t.frame.ends.unit = p.frame.ends.unit := by
    apply Subtype.ext
    rw [ht,hp,Slot.scale_val,Slot.scale_val,t.ratio,p.ratio]
  have he : t.book = p.book := by
    unfold book
    rw [hu]
  exact ⟨he,by rw [t.book_ends,p.book_ends,he],t.price.trans p.price.symm⟩

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free (Estimate)

theorem external_of (hC : 1 ≤ C) (hc : p.frame.cost = C) (hH : 1 ≤ H)
    (h₀ : 0 ≤ r₀) (hm : v * r₀ ≤ markPrice ((β:ℝ)^j))
    (he : Estimate hν S f Q Δ
      (kit e (averaged s.system s.orthogonal e c₀) (averaged s.system s.orthogonal e d₀))
      A ((β:ℝ)^j) C H r₀) :
    p.External hν S f := by
  refine ⟨hC.trans_eq hc.symm,H,r₀,hH,h₀,?_,?_⟩
  · rw [p.price,p.ratio]
    exact hm
  rw [p.protect,p.ratio,hc]
  exact he

end Template

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
