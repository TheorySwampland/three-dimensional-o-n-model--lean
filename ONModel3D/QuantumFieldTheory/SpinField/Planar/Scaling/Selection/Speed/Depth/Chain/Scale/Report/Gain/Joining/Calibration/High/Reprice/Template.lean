module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Invariant

/-! Use the same averaged template for the pair-priced and fully
marked response, including both colour actions on its words. -/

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

theorem invariant : Mark.Orbit.Invariant p.book ℝ :=
  Mark.Orbit.invariant s.system s.orthogonal e ℝ d₀ c₀ rfl rfl

variable {d l q : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ l)]

local notation "B" => p.frame.ratio.val

omit [FiniteDimensional ℝ (low Q Δ l)] in
theorem ready (hP : 0 ≤ P) (h₀ : v * B^3 = B^d)
    (hB : 36 * B^d ≤ B^P) (hr : Range Q Δ l d) (hl : l ≤ P) :
    Data p.result.valid p.result.bound p.gain l P d := by
  have h : 1 < p.frame.ratio.val := one_lt_pow₀ p.frame.period_gt p.frame.long_pos
  refine ⟨?_,h,?_,?_,?_,hr,hl⟩
  · rw [p.price]
    exact p.paid
  · rw [p.price,h₀]
  · exact control s.system e hP h (Real.rpow_pos_of_pos (one_pos.trans h) _).le hB
      p.inner.project p.inner.near p.outer.near
  exact (bijective e p.inner.project p.outer.project).1

theorem supplied (hP : 0 ≤ P) (h₀ : v * B^3 = B^d)
    (hB : 36 * B^d ≤ B^P) (hr : Range Q Δ l d) (hl : l ≤ P)
    (hu : 1/3 ≤ q) (hu' : q < 1/2) (hη : η.val ≤ 1/10) :
    ∃ X : Supply κ Q Δ l d q η,
      Nonempty (Transport p.result.valid p.result.bound p.gain X) :=
  build s p.result.valid p.result.bound p.gain (p.ready hP h₀ hB hr hl) (p.placement q hu)
    hu hu' hη

end Template

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
