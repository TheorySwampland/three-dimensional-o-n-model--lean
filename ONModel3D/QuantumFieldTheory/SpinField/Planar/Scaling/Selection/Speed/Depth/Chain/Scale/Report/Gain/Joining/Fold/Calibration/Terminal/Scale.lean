module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Fill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Select an admissible period power after a prescribed threshold and charge its logarithm once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open scoped Classical

variable {m j N : ℕ} {H r u δ K : ℝ} {S W X Y M : Finset Site}

set_option maxHeartbeats 1100000

open Network.Flow (Frame)
open Network.Flow.Slot (scale scale_val scale_le_one scale_lattice)
open Real (log)

theorem choose_scale {κ : Type} (F : Frame κ) (hF : 1 < F.ratio.val)
    {D B : ℝ} (hD : 0 ≤ D) (hB : 0 < B) (l : ℕ) :
    ∃ k ≥ l, (scale F k).val ≤ 1 ∧ (scale F k).val*D ≤ B ∧
      -log (scale F k).val ≤ ((l:ℝ)+1)*log F.ratio.val + log (1+D/B) := by
  have hx : 1 ≤ 1+D/B := le_add_of_nonneg_right (div_nonneg hD hB.le)
  obtain ⟨n,hn,hg⟩ := exists_nat_pow_near hx hF
  refine ⟨l+1+n,by omega,scale_le_one ..,?_,?_⟩
  · rw [scale_val,inv_mul_le_iff₀ (pow_pos F.ratio.property _)]
    apply (div_le_iff₀ hB).mp
    exact ((le_add_of_nonneg_left zero_le_one).trans hg.le).trans
      (pow_le_pow_right₀ hF.le (by omega))
  rw [scale_val,Real.log_inv,neg_neg,pow_add,
    Real.log_mul (pow_pos F.ratio.property _).ne' (pow_pos F.ratio.property _).ne',
    Real.log_pow,Nat.cast_add,Nat.cast_one]
  exact add_le_add le_rfl (Real.log_le_log (pow_pos F.ratio.property _) hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
