module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Grid.Color
import Mathlib.Tactic.Ring

/-! On a sufficiently fine common lattice choose an integral coarsening for each annulus and a top level covering the whole configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining.Shield.Lattice (axis)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Volume (diameter size_le)
open scoped Classical Topology

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n : ℕ} {H t : ℝ}

private theorem between_scales {x y b : ℝ} (hx : 0 < x) (hy : x ≤ y) (hb : 1 < b) :
    ∃ j : ℕ, x*b^j ≤ y ∧ y ≤ x*b^(j+1) := by
  have he : ∃ j : ℕ, y < x * b^j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (y/x) hb
    exact ⟨j,(div_lt_iff₀' hx).mp hj⟩
  have hv := Nat.find_spec he
  cases hh : Nat.find he with
  | zero =>
    rw [hh,pow_zero,mul_one] at hv
    exact (hv.not_ge hy).elim
  | succ j =>
    refine ⟨j,le_of_not_gt (Nat.find_min he (by omega)),?_⟩
    exact le_of_lt (hh ▸ hv)

theorem spacing_limit : Tendsto (fun n => (width n:ℝ)⁻¹) atTop (𝓝 0) := by
  have hw : Tendsto width atTop atTop := tendsto_atTop_mono
    (fun i : ℕ => by change i ≤ width i; unfold width; omega) tendsto_id
  exact ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hw).inv_tendsto_atTop

variable [Fintype I] [Nonempty I]

theorem chart (hm : 0 < m) (hH : 0 < H) (ht : 4 ≤ t) (p : I → Spot) (d : I → ℕ) :
    ∀ᶠ n in atTop, Nonempty (Chart m n H t p d) := by
  let e (n : ℕ) := (width n:ℝ)⁻¹
  have h₀ : 0 < 64*diameterAt p := mul_pos (by norm_num) (diameter_pos _)
  have hx (i : Position d) : ∀ᶠ n in atTop, H*e n < reach p d t i := by
    have hh := spacing_limit.const_mul H
    rw [mul_zero] at hh
    exact hh.eventually_lt_const (reach_pos _ ht i)
  filter_upwards [eventually_all.mpr hx,spacing_limit.eventually_lt_const h₀] with n hn hn'
  have he : 0 < e n := inv_pos.mpr (Nat.cast_pos.mpr (width_pos _))
  have hw : 1 < (width m:ℝ) := by exact_mod_cast (show 1 < width m by unfold width; omega)
  let a (j : ℕ) := e n * (width m:ℝ)^j
  have ha j : 0 < a j := mul_pos he (pow_pos (zero_lt_one.trans hw) _)
  obtain ⟨j,hj,hj'⟩ := between_scales he hn'.le hw
  choose l hl hu using fun i => between_scales (mul_pos hH he) (hn i).le hw
  choose z hz using fun i => Recovery.Separation.Grid.center ⟨a (l i),ha _⟩ (p i.1).x
  refine ⟨a,ha,by simp [a,e],fun k => by simp only [a,pow_succ,mul_assoc],j+1,hj',?_,
    l,z,fun i => ⌈reach p d t i / a (l i)⌉₊,?_,?_,fun _ => rfl,?_⟩
  · simp only [a,pow_succ]
    rw [← mul_assoc,mul_right_comm (64:ℝ)]
    exact mul_le_mul_of_nonneg_right hj (zero_le_one.trans hw.le)
  · intro i
    dsimp only [a]
    rw [← mul_assoc]
    exact hl i
  · intro i
    refine (hu i).trans_eq ?_
    simp only [a,pow_succ]
    ring
  intro i
  rw [dist_comm]
  exact hz i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
