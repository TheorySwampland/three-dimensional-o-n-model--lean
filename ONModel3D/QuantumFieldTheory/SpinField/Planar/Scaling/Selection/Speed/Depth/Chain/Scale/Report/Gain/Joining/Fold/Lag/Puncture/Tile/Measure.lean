module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Wall
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The number of affected surfaces is at most three times the number of occurrences plus two. Count overlapping layers separately to bound the simultaneous exceptional volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile

open Critical Network MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Recovery.Local.Grid (tile point mem_tile)
open Stress.Fixed.Construction.Mesh.Root (embed nearest)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Ready)
open Contact (Words)
open Survey (Index)
open Real (exp)
open scoped Topology Classical symmDiff

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}
    {j : ℕ} {a v R r δ ε σ : ℝ} {x y z : Point 2} {i c : Site}


theorem union_le {S T : Set (Point 2)} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : MeasureTheory.volume S ≤ ENNReal.ofReal A) (ht : MeasureTheory.volume T ≤ ENNReal.ofReal B) :
    MeasureTheory.volume (S ∪ T) ≤ ENNReal.ofReal (A+B) := by
  rw [ENNReal.ofReal_add ha hb]
  exact (measure_union_le _ _).trans (add_le_add hs ht)

theorem wall_le (hu : Ready ε t j u) (hτ : b.unit.val ≤ 1)
    (hδ : δ ∈ Icc (0:ℝ) 1) (hR : 1 ≤ R)
    (hv : 0 < v) (hv' : v ≤ 3) :
    MeasureTheory.volume (wall b u δ R v) ≤
      ENNReal.ofReal ((2+3*(j:ℝ)) * ((8*(3*F.period*R)^2*Letter.Period.Magnetic.Recovery.Local.Grid.unit)*v)) := by
  let C := (8*(3*F.period*R)^2*Letter.Period.Magnetic.Recovery.Local.Grid.unit)*v
  have hunit : 0 ≤ Letter.Period.Magnetic.Recovery.Local.Grid.unit := measureReal_nonneg
  have hc : 0 ≤ C := by unfold C; positivity
  have he : (3:ℝ) ≤ 3*F.period := le_mul_of_one_le_right (by norm_num) F.period_gt.le
  have hs := le_mul_of_one_le_right (by linarith only [he] : 0 ≤ 3*F.period) hR
  have h₀ := hv'.trans (he.trans hs)
  have h₁ := le_mul_of_one_le_left (zero_le_one.trans hR)
    ((by norm_num : (1:ℝ) ≤ 3).trans he)
  have ho : MeasureTheory.volume (band (origin t) R v ∪ band 0 R v) ≤ ENNReal.ofReal (C+C) :=
    union_le hc hc (band_le _ hv h₁ h₀) (band_le _ hv h₁ h₀)
  have hi (n) : MeasureTheory.volume (inner b u δ v n) ≤ ENNReal.ofReal (C+C+C) := by
    have hr := (mul_le_of_le_one_right (scale_pos b u n).le hδ.2).trans
      ((scale_le hτ hu n).trans ((le_mul_of_one_le_left F.period_pos.le
        (by norm_num : (1:ℝ) ≤ 3)).trans hs))
    exact union_le (add_nonneg hc hc) hc (union_le hc hc (band_le _ hv hr h₀)
      (band_le _ hv hr h₀)) (band_le _ hv hr h₀)
  have hj : MeasureTheory.volume (⋃ n, inner b u δ v n) ≤ ENNReal.ofReal ((j:ℝ)*(C+C+C)) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun n _ => hi n).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Multiset.length_toList,nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    exact mul_le_mul_left (Nat.cast_le.mpr hu.length) _
  exact (union_le (add_nonneg hc hc) (by positivity) ho hj).trans_eq
    (congrArg ENNReal.ofReal (by unfold C; ring))

theorem volume_le (hu : Ready ε t j u) (hτ : b.unit.val ≤ 1)
    (hδ : δ ∈ Icc (0:ℝ) 1) (hR : 1 ≤ R) :
    MeasureTheory.volume (lost b j u δ R) ≤
      ENNReal.ofReal ((2+3*(j:ℝ))*((8*(3*F.period*R)^2*Letter.Period.Magnetic.Recovery.Local.Grid.unit)*(3*(F.period^j)⁻¹))) := by
  refine (measure_mono (subset b hu hδ (zero_le_one.trans hR))).trans
    (wall_le hu hτ hδ hR (mul_pos (by norm_num : (0:ℝ) < 3) (Signal.step F j).property) ?_)
  exact mul_le_of_le_one_right (by norm_num) (inv_le_one_of_one_le₀ (one_le_pow₀ F.period_gt.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile
end
