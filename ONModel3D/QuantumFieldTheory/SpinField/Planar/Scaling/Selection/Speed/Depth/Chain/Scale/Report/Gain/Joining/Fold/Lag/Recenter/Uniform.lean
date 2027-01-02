module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Jump
import Mathlib.Tactic.Linarith

/-! A common bound on each fixed interval for the base speed also holds for the speed that includes the measured displacement. The displacement changes by little-o across any fixed number of steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter

open Finset Filter Asymptotics Meet Selection.Path Selection.Path.Series Selection.Path.Move
open Selection.Path.Secant (derivative)
open Meet.Weight (actual)
open scoped Topology

variable {l : Filter ℕ} {w J u : ℕ → ℝ} {X : Type*} [NormedAddCommGroup X] {d : ℕ → X}

theorem advances (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w) (k : ℕ) :
    (fun s => w (s+k)) =O[l] w := by
  induction k with
  | zero => exact isBigO_refl _ _
  | succ k ih => exact (hn.comp_tendsto (advance hw hJ k)).trans ih

theorem jump_many (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w)
    (hv : (fun s => d (s+1) - d s) =o[l] w) (k : ℕ) :
    (fun s => d (s+k) - d s) =o[l] w := by
  induction k with
  | zero => simp only [Nat.add_zero,sub_self]; exact isLittleO_zero _ _
  | succ k ih =>
    have hh := (hv.comp_tendsto (advance hw hJ k)).trans_isBigO (advances hw hJ hn k)
    exact (hh.add ih).congr_left fun s => sub_add_sub_cancel _ _ _

theorem step_comparable (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w)
    (hu : Depth.Uniform l u 2) (_hp : ∀ n, 0 ≤ u n)
    (he : w = Radial.Measured.cost d u 1)
    (hv : (fun s => d (s+1) - d s) =o[l] w) (k : ℕ) :
    ∀ᶠ s in l, w (s+k) ≤ 4 * w s ∧ w s ≤ 4 * w (s+k) := by
  filter_upwards [(jump_many hw hJ hn hv k).bound (half_pos one_pos),
    hu k,(advance hw hJ k).eventually (hu k),hw.pos] with s hs hi hj h₀
  have h₁ := hi (s+k) (by unfold Nat.dist; omega)
  have h₂ := hj s (by unfold Nat.dist; omega)
  rw [Real.norm_of_nonneg h₀.le] at hs
  have ht := abs_le.mp (abs_norm_sub_norm_le (d (s+k)) (d s))
  simp only [he,Radial.Measured.cost,scale,pow_one] at hs ⊢
  constructor <;> linarith only [hs,h₁,h₂,ht.1,ht.2,_hp s,_hp (s+k),
    norm_nonneg (d s),norm_nonneg (d (s+k))]

theorem uniform (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w)
    (hu : Depth.Uniform l u 2) (hp : ∀ n, 0 ≤ u n)
    (he : w = Radial.Measured.cost d u 1)
    (hv : (fun s => d (s+1) - d s) =o[l] w) :
    Depth.Uniform l w 4 := by
  intro k
  have hc := step_comparable hw hJ hn hu hp he hv
  filter_upwards [(eventually_all_finset (range (k+1))).mpr
    (fun j _ => (hc j).and ((previous hw hJ j).eventually (hc j)))] with s hs i hi
  rcases le_total s i with h|h
  · rw [Nat.dist_eq_sub_of_le h] at hi
    have he := (hs (i-s) (mem_range_succ_iff.mpr hi)).1.2
    rwa [Nat.add_sub_of_le h] at he
  rw [Nat.dist_eq_sub_of_le_right h] at hi
  have he := (hs (s-i) (mem_range_succ_iff.mpr hi)).2.1
  rw [show s - (s-i) = i by omega,show i+(s-i) = s by omega] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end
