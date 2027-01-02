module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pair.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Model
import Mathlib.Tactic.Linarith

/-! A stronger template on the same rows can be repriced after choosing
the spherical model of the low pressure grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Filter Network Network.Flow Critical NonGaussian
open Network.Eliminate (low Label)
open Letter.Period.Magnetic.Placement (loss)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport paired_height)
open scoped Classical

variable {Q : FieldLaw 2} {Δ σ A U u : ℝ} {η : Wide} {β r : ℕ}
    {ν : Collision.State} {S : LatticeFamily} {ψ : RealTest}
    (sp : Spectrum Q Δ)
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3))
    [FiniteDimensional ℝ (low Q Δ 3)]

set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024


def protection (U : ℝ) (β : ℕ) := 64 * (16 * (U * (β:ℝ))) * (β:ℝ)

theorem protection_le (hU : 4096 ≤ U) (hβ : 1 < β) : U ≤ protection U β := by
  have hh : 0 ≤ U := (by norm_num : (0:ℝ) ≤ 4096).trans hU
  have hb : 1 ≤ (β:ℝ) := by exact_mod_cast hβ.le
  have hu := le_mul_of_one_le_right hh hb
  have hv := le_mul_of_one_le_right (hh.trans hu) hb
  unfold protection
  linarith only [hu,hv,hh]

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {P : ℝ} [FiniteDimensional ℝ (low Q Δ P)] {sp y}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {a b cost : ℝ} {j : ℕ} {c : κ → Label a b →₀ ℝ}
    {v : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y a b A β j c v cost)

structure Companion (d u : ℝ) (η : Wide) (U : ℝ) where
  strong : Grade.Template sp e q y a b (protection U β) β j c v cost
  book : strong.book = t.book
  ends : strong.frame.ends = t.frame.ends
  cost_eq : strong.frame.cost = t.frame.cost
  gain : strong.gain.a = t.gain.a
  weak_vacuum : t.VacuumRow
  points : strong.PointRows
  vacuum : strong.VacuumRow
  spacious : strong.spacious
  acquire : ∀ C₀ : ℝ, ∃ X : Supply κ Q Δ 3 d u η, C₀ ≤ X.F.cost ∧
    Nonempty (Transport strong.result.valid strong.result.bound strong.gain X)

variable {d : ℝ} {t} (p : Companion t d u η U)

include p in
theorem Companion.fit (hU : 4096 ≤ U) (hβ : 1 < β) : Fit {t.frame with protect := U} := by
  have hl : U ≤ p.strong.frame.protect := (protection_le hU hβ).trans_eq p.strong.protect.symm
  exact (p.strong.result.valid.fit.weaken hU hl).same_ends
    (t.period.trans p.strong.period.symm) (t.long.trans p.strong.long.symm) p.ends.symm

theorem Companion.amount {M : Registration.Model t.frame}
    (hM : M.guard = 16*(U*t.frame.period)) :
    p.strong.frame.protect = 64*M.guard*t.frame.period := by
  rw [p.strong.protect,hM,t.period]
  rfl

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
