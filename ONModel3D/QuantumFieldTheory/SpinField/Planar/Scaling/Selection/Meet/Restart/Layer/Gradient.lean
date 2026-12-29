module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Block
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring

/-! Reorder the absolutely summable series over every translate
of every layer. This gives a one-site derivative invariant under
translation of the input interaction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open Reference Reading Reading.Orbit MeasureTheory Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} (hk : K.push q = q)
    (hh : Homogeneous q)

open StatisticalMechanics LocalTest
open Reading.Orbit renaming weight → stageWeight
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)

def difference (q : Letters A) (i : Site) : Hilbert q →L[ℝ] Hilbert q :=
  ContinuousLinearMap.id ℝ _ - condition q i

omit [Nonempty A] in
theorem difference_bound (i : Site) (f : Hilbert q) : ‖difference q i f‖ ≤ 2 * ‖f‖ := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (condition_le i f))

theorem difference_outside {i u : Site} (r : ℕ) (f : Hilbert q)
    (hu : u ∉ move i (box r)) : difference q i (atom hk r u f) = 0 := by
  refine sub_eq_zero.mpr (atom_fixed hk r u f ?_).symm
  rw [mem_move_box,norm_sub_rev,← mem_move_box]
  exact hu

include hh in
theorem absolute (i : Site) (h : regular hk) :
    Summable (fun x : ℕ × Site => ‖difference q i (atom hk x.1 x.2 h.val)‖) := by
  refine (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun r => ?_,?_⟩
  · refine summable_of_ne_finset_zero (s := move i (box r)) fun u hu => ?_
    rw [difference_outside hk r h.val hu,norm_zero]
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) ?_
    ((slice_summable hk h 3).mul_left 16)
  intro r
  rw [tsum_eq_sum (s := move i (box r)) (fun u hu => by
    rw [difference_outside hk r h.val hu,norm_zero])]
  refine (sum_le_sum (g := fun _ => 2 * ‖(source hk).slice cubes r h.val‖)
    (fun u _ => (difference_bound i (atom hk r u h.val)).trans_eq
    (congrArg ((2:ℝ) * ·) (atom_isometry hk hh r u h.val)))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card_bound i r le_rfl)
    (by positivity : 0 ≤ 2 * ‖(source hk).slice cubes r h.val‖)).trans_eq ?_
  ring

variable {hk} (e : Estimates hk)

theorem gradient_sum (i : Site) (h : regular hk) :
    HasSum (fun u => difference q i (translate hh u h.val)) (gradient hh e i h).val := by
  let F (x : ℕ × Site) := difference q i (atom hk x.1 x.2 h.val)
  have hs : Summable F := (absolute hk hh i h).of_norm
  have he : ∑' x, F x = (gradient hh e i h).val := by
    rw [hs.tsum_prod]
    change _ = difference q i (∑' r, contribution hk (move i (box r)) r h)
    rw [ContinuousLinearMap.map_tsum _ (norm_summable hk hh i h).of_norm]
    refine tsum_congr fun r => ?_
    rw [contribution,map_sum]
    exact tsum_eq_sum (fun _ hu => difference_outside hk r h.val hu)
  have ht : HasSum (F ∘ Prod.swap) (gradient hh e i h).val :=
    (Equiv.prodComm Site ℕ).hasSum_iff.mpr (hs.hasSum_iff.mpr he)
  exact ht.prod_fiberwise fun u => (difference q i).hasSum (atom_hasSum hk hh u h)

theorem gradient_shift (i u : Site) (h : regular hk) :
    gradient hh e i (shiftMap hk hh u h) = gradient hh e i h := by
  apply Subtype.ext
  refine (gradient_sum hh e i _).unique ?_
  have he := (Equiv.addRight u).hasSum_iff.mpr (gradient_sum hh e i h)
  simpa only [Function.comp_def,Equiv.coe_addRight,translate_add,
    ContinuousLinearMap.comp_apply,shiftMap_apply] using he

theorem gradient_flux (i u : Site) (h : regular hk) :
    gradient hh e i (shiftMap hk hh u h - h) = 0 := by
  rw [map_sub,gradient_shift,sub_self]

theorem gradient_block (i : Site) (h : regular hk) :
    gradient hh e i (block hk hh h) = (box m).card • gradient hh e i h := by
  simp only [block,LinearMap.sum_apply,map_sum,gradient_shift,sum_const]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
