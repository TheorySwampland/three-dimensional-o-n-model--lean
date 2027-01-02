module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Kernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The density compensation costs at most three halves per shell. The actual charge of the marked diagram pays a factor two, giving a summable operator norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ}
    {c : Option (Fin F.ends.count)} {j : ℕ} {y : Point 2} {δ : ℝ}
open Time (Fits Enclosed Margin extent height)

open Network.Flow (Weight)
open Flow.Room (Ample)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2048

theorem level_le (F : Frame κ) (N : Tuning κ) (α : Wide) (c : Option (Fin F.ends.count))
    (j : ℕ) (y : Point 2) :
    let p := hull F N c j y
    |keep F N c j y| * F.diagram.level α (Flow.pad p.1 p.2) ≤
      F.bound * F.diagram.level α (Flow.pad (scene F c Frame.unit j) Frame.unit) := by
  intro p
  unfold keep Weight.trim
  split_ifs with h
  · exact h.level α
  rw [abs_zero,zero_mul]
  exact mul_nonneg F.bound_nonneg (F.diagram.level_pos ..).le

theorem unit_le (a : Ample F N F.bound) (hf : Flow.Fit F) (α : Wide)
    (c : Option (Fin F.ends.count)) (j : ℕ) :
    (2:ℝ)^j * F.diagram.level α (Flow.pad (scene F c Frame.unit j) Frame.unit) ≤ F.bound := by
  let v := Flow.pad (scene F c Frame.unit j) Frame.unit
  have hi : Weight.Pays (F.diagram.pull (fun _ : Unit => v) measurable_const)
      Weight.one (fun _ => F.puff j) F.bound () := paid a hf c j
  have he := hi.level α
  rw [Weight.one_level,mul_one] at he
  have hl : (2:ℝ)^j ≤ |F.puff j| :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ F.ratio_ge)).trans (le_abs_self _)
  exact (mul_le_mul_of_nonneg_right hl (F.diagram.level_pos α v).le).trans he

def tax (F : Frame κ) (N : Tuning κ) (α : Wide) (δ : ℝ) (c : Option (Fin F.ends.count))
    (j : ℕ) (y : Point 2) :=
  let p := hull F N c j y
  keep F N c j y * exp (δ * extent F p) * F.diagram.level α (Flow.pad p.1 p.2)

theorem measurable_tax (F : Frame κ) (N : Tuning κ) (α : Wide) (δ : ℝ)
    (c : Option (Fin F.ends.count)) (j : ℕ) : Measurable (tax F N α δ c j) := by
  have hm := measurable_hull F N c j
  exact ((measurable_keep ..).mul (measurable_const.mul
    ((Time.measurable_extent F).comp hm)).exp).mul
      (F.diagram.measurable_level.comp (measurable_const.prodMk
        (Flow.measurable_pad.comp hm)))

def price (F : Frame κ) (N : Tuning κ) (δ : ℝ) :=
  exp (δ * (log 2 + offset F N)) * F.bound^2

theorem price_nonneg (F : Frame κ) (N : Tuning κ) (δ : ℝ) : 0 ≤ price F N δ :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem tax_bound (a : Ample F N F.bound) (hf : Flow.Fit F) (hd : Margin F δ) (α : Wide)
    (c : Option (Fin F.ends.count)) (j : ℕ) (y : Point 2) :
    |(region F N c j).indicator (tax F N α δ c j) y| ≤ price F N δ * (3/4)^j := by
  by_cases hy : y ∈ region F N c j
  · rw [Set.indicator_of_mem hy]
    let v := Flow.pad (scene F c Frame.unit j) Frame.unit
    let e := exp (δ * (log 2 + offset F N))
    have hr : 0 ≤ e := (Real.exp_pos _).le
    have hn := F.bound_nonneg
    have hu : F.diagram.level α v ≤ F.bound / 2^j := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact unit_le a hf α c j
    unfold tax
    dsimp only
    rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (F.diagram.level_pos ..),
      mul_right_comm]
    refine (mul_le_mul ((level_le F N α c j y).trans (mul_le_mul_of_nonneg_left hu hn))
      (expense_bound hd hy) (Real.exp_pos _).le (by positivity)).trans_eq ?_
    change F.bound * (F.bound / 2^j) * (e * (3/2)^j) = e * F.bound^2 * (3/4)^j
    rw [show (3/4:ℝ) = (3/2)/2 by norm_num,div_pow (3/2:ℝ) 2]
    ring
  rw [Set.indicator_of_notMem hy,abs_zero]
  exact mul_nonneg (price_nonneg ..) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
