module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Rungs
import Mathlib.Tactic.Ring

/-! Pay for the bilateral phase at each rung using the given shell margin. The half-discount on the marked sum leaves a summable factor of three quarters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Network
open Network.Flow (Wide Frame Tuning Weight Symbol)
open scoped Topology _root_.Ring

variable {P G W : Type} [MeasurableSpace P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {κ : Type} {F : Frame κ} {o : F.Tables} {δ τ : ℝ}
    {M : F.Tables → G →L[ℝ] G}

local notation "Col" => G →L[ℝ] W
local notation "Mtx" => W →L[ℝ] W
local notation "Op" => G →L[ℝ] G
local notation "Act" => (G →L[ℝ] W) →L[ℝ] G →L[ℝ] W

open Chart.Phase (along geometric)

theorem fee_paid (h : Time.Margin F δ) (L : Table.Map P →L[ℝ] W →L[ℝ] W)
    {c : ℕ → ℝ} (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) (out : Bool) (d : ℕ) :
    Paid (Time.discount F δ) (Shell.jump F.long out d) (fee L c) := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).mul_left ((3/2)^d * ‖L‖)
  unfold Paid
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg (fee L c i))
    (inv_nonneg.mpr (pow_nonneg h.unit.1.le _))) (fun j => ?_) hs
  have he := (fee_bound L c j).trans (mul_le_mul_of_nonneg_right (hc j) (norm_nonneg L))
  refine (mul_le_mul he (Shell.jump_price h out d j)
    (inv_nonneg.mpr (pow_nonneg h.unit.1.le _))
    (mul_nonneg (by positivity) (norm_nonneg L))).trans_eq ?_
  rw [show (3/4:ℝ) = 1/2*(3/2) by norm_num,mul_pow]
  ring

theorem lifted_sum [CompleteSpace W] (h : Time.Margin F δ) (S : F.Quantity o (P × ℕ))
    (α : Wide) (L : Table.Map P →L[ℝ] W →L[ℝ] W)
    {c : ℕ → ℝ} (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) (out : Bool) (d : ℕ)
    (T : F.Tables) (B : Op)
    (he : ∀ i, recover (Time.discount F δ) i (charges (Time.discount F δ) (1+B)) =
      geometric (1+B) i) (Z : Col) :
    HasSum (fun j => c j • (L (level P j (slice _ α (S.map T)))).comp
        (Z.comp (geometric (1+B) (Shell.jump F.long out d j))))
      (lifted S α L c F.long out d (Time.discount F δ) T B Z) := by
  refine ((fee_paid h L hc out d).apply h.unit.1 (slice _ α (S.map T))
    (charges _ (1+B)) Z).congr_fun fun j => ?_
  rw [he,fee,_root_.smul_apply,ContinuousLinearMap.comp_apply]
  rfl

theorem release_le (F : Frame κ) (j : ℕ) : |F.release j| ≤ (1/2:ℝ)^j :=
  (F.release_bound j).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end
