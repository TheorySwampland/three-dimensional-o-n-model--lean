module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Dual
import Mathlib.Tactic.NormNum

/-! The stationary reading of a high template gives fixed real marks at a strictly better rate than requested. -/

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

open Letter.Packet.Field.Annulus.Symmetry (sector_finite)


open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedLaw)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (PointLimit Data Marked Heights)
open scoped Topology

variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {d : I → ℝ} {R : I → FieldLaw 2}
    {s : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c₀ : κ → Label a b →₀ ℝ} {d₀ : κ → Outside →₀ ℝ} {v : ℝ}

namespace Template

variable (p : Template s e u y a b A β j c₀ d₀ v)

def reads (l : Filter I) (k : I → Kernel 2) (d : I → ℝ) : Prop :=
  ∃ η : Wide, η.val ≤ 1/10 ∧ Along p.gain p.book η l k d

theorem marked (hi : ∀ᶠ i in l, Data (R i) (k i) (d i))
    (hd : Tendsto d l (𝓝 Δ)) (hp : PointLimit l k (normalizedKernel Q))
    (h : p.reads l k d) :
    ∃ c e : κ → Cut.Combination, IsUnit (Cut.gram (Cut.reference Q Δ) c e) ∧
      Marked l k d p.frame.ratio.val (2*p.gain.rate) c e := by
  obtain ⟨η,hη,ha⟩ := h
  have h₀ : Data (normalizedLaw Q) (normalizedKernel Q) Δ :=
    ⟨s.system.regular.products,s.system.moments,s.system.normalized,
      s.system.geometry.conformal,s.system.geometry.bounded⟩
  exact ha.real h₀ hi hd hp (p.room le_rfl (by norm_num) hη) p.book_ends
    (p.placement _ le_rfl)
    ((law_agrees _ _).real_dual p.result.valid p.result.control.dual')

theorem faster {D D' : ℝ} (hD : D ≤ D') (h : v = (((β:ℝ)^j)^D' / ((β:ℝ)^j)^3)) :
    2 * p.gain.rate < (p.frame.ratio.val⁻¹)^D := by
  have he : p.gain.a = p.frame.ratio.val^D' / p.frame.ratio.val^3 := by
    rw [p.price,p.ratio,h]
  rw [p.gain.rate_eq he,← mul_assoc]
  have hb := inv_pos.mpr p.frame.ratio.property
  refine (mul_lt_of_lt_one_left (Real.rpow_pos_of_pos hb D') (by norm_num)).trans_le ?_
  exact Real.rpow_le_rpow_of_exponent_ge hb (inv_le_one_of_one_le₀ p.frame.ratio_ge) hD

end Template

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
