module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Fold
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The two half-discounts of the period update leave precisely
the energy-three compensation on each marked chain. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Slot (discount atLevel atLevel_entry ladders sampled_entry)
open Filter
open Flow.Frame (level)
open scoped Topology

variable {κ ι : Type} {F : Frame κ}

theorem discount_cube (F : Frame κ) (n : ℕ) :
    discount F (F.ratio.val^3) n = (1/2:ℝ)^n * (1/2)^n := by
  have hb : 0 < F.ratio.val := F.ratio.property
  rw [discount,div_eq_iff (show F.rung (n+1) ≠ 0 by rw [Frame.rung]; positivity),
    mul_assoc,F.rung_level,← mul_assoc,← mul_pow,mul_inv_cancel₀ (by norm_num : (1/2:ℝ) ≠ 0),
    one_pow,one_mul]

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Family → ℝ}
    (s : F.Solvable ι N r o V) (u : Wide)
    {P : (κ → ℝ) →L[ℝ] ι → ℝ} {S : (ι → ℝ) →L[ℝ] κ → ℝ}

set_option maxHeartbeats 500000 in
theorem step_near (hp : s.fold = Frame.array P) (hs : s.spread = Frame.array S) :
    ∀ᶠ y in 𝓝 (F.slice o u.width), ∀ n : ℕ,
      (1/2:ℝ)^n • matrix (level n (s.rates u y)) =
        P.comp (((discount F (F.ratio.val^3) n • atLevel (n+1) (ladders o u y)).comp
          (dual s u y)).comp S) := by
  filter_upwards [sampled_entry u s.coefficients rfl,sampled_entry u (F.ladders o) rfl,
    sampled_entry u s.twin rfl] with y hc hl hd n
  rw [ContinuousLinearMap.smul_comp,ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul,discount_cube]
  refine matrix_ext fun i j => ?_
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,entry_matrix,level,pullback_apply,mul_assoc,
    Frame.Solvable.rates,Frame.entry_compress]
  apply congrArg (_ * ·)
  apply congrArg (_ * ·)
  refine (hc (n,i,j)).trans ?_
  rw [Frame.Solvable.coefficients,hp,hs]
  refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
  rw [entry_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [atLevel_entry,ladders,dual,entry_matrix]
  exact congrArg₂ (· * ·) (hl _).symm (hd _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
