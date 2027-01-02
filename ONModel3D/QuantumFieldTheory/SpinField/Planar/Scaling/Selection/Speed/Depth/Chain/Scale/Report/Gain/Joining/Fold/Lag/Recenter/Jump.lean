module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Measured
import Mathlib.Tactic.Linarith

/-! The displacement changes by little-o of the measured speed. The coefficient at degree one vanishes in the limit, and both higher terms and the actual adjacent error gain a full extra power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter

open Finset Filter Asymptotics Meet Selection.Path Selection.Path.Series Selection.Path.Move
open Selection.Path.Secant (derivative)
open Meet.Weight (actual)
open scoped Topology

variable {l : Filter ℕ} {w J u : ℕ → ℝ} {X : Type*} [NormedAddCommGroup X] {d : ℕ → X}

theorem jump [NormedSpace ℝ X] {v : Family ℕ X X}
    (hw : PositiveScale l w) (hd : ∀ᶠ s in l, ‖d s‖ ≤ w s)
    (hv : BoundedCoeff l v) (hbase : ∀ s, origin (v s) = d s)
    (ht : Tendsto (fun s => origin (derivative v s)) l (𝓝 0))
    (ha : Adjacent l w d v) :
    (fun s => d (s+1) - d s) =o[l] w := by
  have hd₀ : d =O[l] w := IsBigO.of_norm_eventuallyLE hd
  have hx : (fun s => origin (derivative v s) (d s)) =o[l] w := by
    refine isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [hd,(tendsto_zero_iff_norm_tendsto_zero.mp ht).eventually_le_const hε] with s hs he
    exact ((origin (derivative v s)).le_opNorm _).trans
      (mul_le_mul he (hs.trans (Real.le_norm_self _)) (norm_nonneg _) hε.le)
  obtain ⟨m,hm,h₁⟩ := ((ha 2).and (eventually_ge_atTop 1)).exists
  have he := Move.lower (N := 2) hv hd₀ hw.zero h₁ le_rfl
  have h₂ : (fun s => w s ^ 2) =o[l] w := by
    simpa only [Function.comp_apply,pow_one] using!
      (isLittleO_pow_pow (by decide : 1 < (2:ℕ))).comp_tendsto hw.zero
  have hs := ((he.sub hm).trans_isLittleO h₂).add hx
  refine hs.congr_left fun s => ?_
  change jet v m d s - jet v 1 d s - (jet v m d s - origin (v (s+1))) +
    origin (v s).derivSeries (d s) = _
  have hzero : v s 0 (fun _ => d s) = d s :=
    (congrArg (v s 0) (Subsingleton.elim _ _)).trans (hbase s)
  rw [origin_deriv,hbase,show jet v 1 d s = d s + v s 1 (fun _ => d s) by
    rw [jet_eq_sum,sum_range_succ,sum_range_one,term,term,hzero]]
  abel

theorem advance (hw : PositiveScale l w) (hJ : Depth.Common l w J) (k : ℕ) :
    Tendsto (fun s => s+k) l l := by
  induction k with
  | zero => exact tendsto_id
  | succ k ih => exact (Contact.shifted hw hJ le_rfl).comp ih

theorem previous (hw : PositiveScale l w) (hJ : Depth.Common l w J) (k : ℕ) :
    Tendsto (fun s => s-k) l l := by
  have ht := (Residue.Depth.room_limit hw (Contact.room hw hJ.nonneg hJ.room)).2
  apply hJ.moves hw (L := 1)
  filter_upwards [ht.eventually_ge_atTop k] with s hs
  rw [one_mul]
  exact Nat.cast_le.mpr (show Nat.dist s (s-k) ≤ actual w J s by unfold Nat.dist; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end
