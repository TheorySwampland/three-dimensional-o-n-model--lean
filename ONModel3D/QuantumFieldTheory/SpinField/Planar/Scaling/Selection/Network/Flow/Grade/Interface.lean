module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Panel

/-! The measured high template provides the two real charts, invariance of the open column and row, and the simplicity test at every linked exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Template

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

open Mark (Trace Linked panel gram)
open Mark.Group (coeff action)
open Joint.Change (weightedPanel kernelMatrix realArray)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Period Letter.Period.Magnetic
open Slot (Room Placement Local)
open scoped Matrix Classical

variable {s : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c₀ : κ → Label a b →₀ ℝ} {d₀ : κ → Outside →₀ ℝ} {v : ℝ}
    (p : Template s e u y a b A β j c₀ d₀ v)

variable {J : Type} [CommRing J] [Algebra ℝ J] {L : Mark.Space J →ₗ[J] J}
    {D : Module.End J (κ → J)}

local notation "S" => coeff J (Grade.Fixed.spread s e u)
local notation "U" => coeff J (Grade.Fixed.fold s e u)

set_option maxHeartbeats 1000000 in
theorem column (hd : ∀ y, gram p.frame L (D y) = y) (x : ι → J) (g : Group3) :
    action J g ((panel p.frame L D hd).F (S *ᵥ x)) = (panel p.frame L D hd).F (S *ᵥ x) :=
  Mark.Group.Band.panel_column s e u (b := p.book) (F := p.frame) p.book_ends (c := c₀) rfl hd x g

set_option maxHeartbeats 1000000 in
theorem row (hd : ∀ y, gram p.frame L (D y) = y) (hL : ∀ g x, L (action J g x) = L x)
    (n : ℕ) (x : ι → J) :
    S *ᵥ (U *ᵥ (panel p.frame L D hd).row ((panel p.frame L D hd).F (S *ᵥ x)) n) =
      (panel p.frame L D hd).row ((panel p.frame L D hd).F (S *ᵥ x)) n :=
  Mark.Group.Band.panel_row s e u (b := p.book) (F := p.frame) p.book_ends (c := c₀) (d := d₀) rfl rfl hd hL n x

theorem chart :
    p.result.solution.fold = Frame.array (Grade.Fixed.fold s e u) ∧
    p.result.solution.spread = Frame.array (Grade.Fixed.spread s e u) ∧
    (Grade.Fixed.fold s e u).comp (Grade.Fixed.spread s e u) = 1 :=
  ⟨p.result.fold,p.result.spread,ContinuousLinearMap.ext (Grade.Fixed.retract s e u)⟩

variable {q : ℝ} {w : Wide} (h : Room p.frame q w (p.frame.ratio.val^3)) (l : Placement p.frame q)
    {σ : Type} [Fintype σ] [DecidableEq σ] {x : (σ → ℝ) → Table.Map p.frame.Tone}
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = p.frame.slice p.result.table w.width)
    (Z : σ → MvPowerSeries σ ℝ) (M : ℕ) (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)

local notation "Q₀" => Separated.Quotient Z M

set_option maxHeartbeats 1400000 in
include h hx hx₀ in
theorem simple {L : Mark.Space Q₀ →ₗ[Q₀] Q₀} {B : Module.End Q₀ (κ → Q₀)}
    {hd : ∀ y, gram (J := Q₀) p.frame L (B y) = y} {O : Family} {U₀ : Local p.frame q → Mark.Space Q₀}
    {φ : Mark.Space Q₀ →ₗ[Q₀] Q₀}
    (hb : Linked (J := Q₀) L l (panel (J := Q₀) p.frame L B hd)
      ((Trace.jet Z M).diagram p.result.table w x) U₀ O φ) {d : ℕ} (hp : d ≠ 0) :
    let b := weightedPanel (R := Q₀) (panel (J := Q₀) p.frame L B hd) (p.frame.ratio.val^3)
    let Y := kernelMatrix (R := Q₀) b (realArray Z M (Grade.Fixed.fold s e u))
      (realArray Z M (Grade.Fixed.spread s e u))
    Pole.Simple (fun n => Pole.realMatrix (J := Q₀) (Separated.residue hz) (Y n))
      (Pole.realMatrix (J := Q₀) (Separated.residue hz) (realArray Z M p.result.data.project)) d := by
  have hs := Grade.Fixed.slice s e u (Gain.large p.frame) p.inner.equivariant p.outer.equivariant
  exact p.result.simple hs h l hx hx₀ Z M hz hb hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Template
end
