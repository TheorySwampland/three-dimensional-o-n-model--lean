module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.RadialKit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Ready
import Mathlib.Tactic.Linarith

/-! The magnetic response and its period data for an actual pair of inner and outer templates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical
open Eliminate (low Label realize)
open Equator.Rigid (normalizedKernel)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Mobius.Table (Outside diagram)
open Mobius.Table.Annular (kit)
open Diagram (Graph)
open ContinuousLinearMap (adjoint)

variable {Q : FieldLaw 2} {Δ a b : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {r : ℕ}

/-- A reference response with its magnetic inputs specified. -/
abbrev Result (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    (c : κ → Label a b →₀ ℝ) (d : κ → Outside →₀ ℝ) (F : Frame κ) (N : Tuning κ) :=
  Calibration s e u y F N (kit e c d)
    (Coordinate.synth e (realize e c Q Δ)) (Coordinate.read e (adjoint (realize e d Q Δ)))
    (Coordinate.dual e (realize e c Q Δ) (adjoint (realize e d Q Δ)))

namespace Ready

variable {s : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    {c : κ → Label a b →₀ ℝ} {d : κ → Outside →₀ ℝ} {F : Frame κ} {N : Tuning κ}

theorem calibration (h : Ready s e c d F.protect F.ratio.val)
    (hb : Diagram.Weight.Bound F.cost (fun ω : Graph F.protect F.ratio.val =>
      diagram (normalizedKernel Q) Δ (kit e c d) F.ratio.val ω.2.val))
    (hf : Fit F) (hs : F.Soft N) (hp : F.Paid N F.bound) (hn : N.finer ≠ 0)
    (hi : F.Prints Δ (kit e c d)) :
    Nonempty (Result s e u y c d F N) := by
  have hB : 2 ≤ F.ratio.val := by linarith only [hf.protect,hf.ratio_ge]
  have hC := Coordinate.control e s.system hB h.inner.near h.outer.near h.gram
  have hL := Invariant.slice s e u (one_lt_two.trans_le hB) h.inner.symmetric h.outer.symmetric
  have hR := Coordinate.linearKit e c d h.inner.radius s.system.geometry.conformal
  exact s.calibrate e u y ⟨s.system.geometry,hR,Coordinate.small e c d h.inner.radius,hf,
    hs,hp,hi⟩ hb hn hC hL

end Ready

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
