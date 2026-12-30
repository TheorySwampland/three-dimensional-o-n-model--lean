module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Batch
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Wall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A full cube wall screens the inner region. The portion away
from the record pays the cubic separation cost. The remainder is
another information density with the far portion already read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall.Band

open Finset StatisticalMechanics Prior.Volume Prior.Sheet
open Window.Ramp (neighbor_ball)
open Window.Ramp.Budget (FiniteCover)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (neighbors)
open Plane (sample)

variable {m n R s : ℕ} {c : Site} {J P T V : Finset Site} {C : ℝ}
    (h : Band m c R J P T)
include h

theorem region (hv : V ⊆ move c (box (2*R))) : neighborhood V ⊆ box m :=
  (neighbors hv).trans ((neighbor_ball c (2*R)).trans
    ((cube_mono (by have := h.pos; omega)).trans h.room))

theorem screen (hs : Heights R s) (x : Config) :
    gain m J P T x = gain m J P (shell c s \ J) x - gain m (J ∪ T) P (shell c s \ J) x := by
  let V := move c (box s)
  let S := shell c s \ J
  have hp : P ⊆ V := h.inner.trans (cube_mono (by have := hs.1; omega))
  have ht : Disjoint T V := h.gap.mono_right (cube_mono hs.2)
  have he : neighborhood V ⊆ V ∪ (J ∪ S) := by
    intro z hz
    by_cases hv : z ∈ V
    · exact mem_union_left _ hv
    refine mem_union_right _ (mem_union.mpr (or_iff_not_imp_left.mpr fun hj =>
      mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨neighbor_ball c s hz,hv⟩,hj⟩))
  have hz : gain m (J ∪ S) P T x = 0 := by
    rw [gain_info (ht.mono_right hp).symm]
    exact info_zero he hp ht x
  have h₁ := gain_add m J P T S x
  rw [union_comm T S,gain_add,hz,add_zero] at h₁
  exact eq_sub_of_add_eq h₁.symm

theorem reduction (hs : Heights R s) (hn : 0 < n) (hc : FiniteCover C 3) :
    Expense (sample m).toMeasure (fun x =>
      gain m J P T x - C*8^3*(n:ℝ)^3 -
      gain m (J ∪ away c s R n J) P (near c s R n J) x) 4 := by
  have hh := h.shell_inside hs
  have hw : away c s R n J ⊆ move c (box (2*R)) := away_inside.trans hh
  have hp := h.first.trans h.inside
  have hj := h.pins.trans h.inside
  have h₁ := far hc h.pos (step_pos hn) (step_bound hn |>.trans (by norm_num))
    (hw.trans (cube_mono (by omega))) (fun _ hx _ hy => h.separation hs hn hx hy)
    (h.region (union_subset (union_subset h.pins h.first) hw))
  have hd : Disjoint P (shell c s \ J) := (h.shell_apart hs).mono_right sdiff_subset
  have h₂ := negative (union_subset hj h.outer) hp (sdiff_subset.trans (hh.trans h.inside)) hd
  have he := h₁.add h₂
  rw [show (3:ℝ)+1 = 4 by norm_num] at he
  refine he.mono ((continuous_gain.sub continuous_const).sub continuous_gain) fun x => ?_
  have hf := h.screen hs x
  rw [← wall_parts c s R n J,gain_add,wall_parts] at hf
  rw [step,one_div,inv_inv,mul_pow]
  linarith only [hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall.Band
end
