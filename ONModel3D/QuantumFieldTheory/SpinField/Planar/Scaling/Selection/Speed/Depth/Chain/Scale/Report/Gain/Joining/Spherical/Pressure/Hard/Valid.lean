module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Density
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A common graph for the global bound, with each magnetic unit chosen
at the distance to the nearest different point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow
open Atlas (Cell embed embed_norm origin)
open QFTInfra.Foundation (Point Config radius)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {n : ℕ} {r : ℝ}
    (M : Model F) (c : Fin n → Fin 2) (x : Config 2 n) (a : Fin n → Spacing)

variable {M c x a}

theorem valid {I : Type} {u : I → Atlas.Space} {S : Finset I}
    (ht : ∀ i, F.period^F.octave (a i).val = (a i).val)
    (hs : ∀ i, M.guard*(a i).val ≤ 1)
    (hd : Pairwise fun i j => M.guard*(a i).val + M.guard*(a j).val < chord (x i) (x j))
    (hl : ∀ i, ∃ j ∈ S, dist (embed (x i)) (u j) + M.guard*(a i).val ≤ M.radius*r) :
    M.Valid u r S (legs c x a) := by
  refine ⟨ht,?_,Mixed.Graph.internal_of_bounded ?_ ?_,?_,?_⟩
  · intro i j hij
    left
    change M.guard*(legs c x a).finalScale F.ratio.val i +
      M.guard*(legs c x a).finalScale F.ratio.val j < _
    erw [final,final,position,position]
    exact hd hij
  · intro i
    erw [center]
    norm_num
  · intro i
    erw [final]
    exact hs _
  · intro i _
    erw [center]
    norm_num
  intro i
  erw [position,final]
  exact hl _

variable (M c x)

def adapt (r : ℝ) (i : Fin n) := tick M (r*nearest x i)

theorem adapt_small (hr : 0 < r) (hx : Function.Injective x) (i : Fin n) :
    M.guard*(adapt M x r i).val ≤ r/4 := by
  refine (tick_upper M (mul_pos hr (nearest_pos hx i))).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hr.le (nearest_upper _ _))
    (by norm_num)

theorem adapt_valid (hr : 0 < r) (hu : r ≤ 1) (hr' : 1 ≤ M.radius) (hx : Function.Injective x) :
    M.Valid (embed ∘ x) r Finset.univ (legs c x (adapt M x r)) := by
  refine valid (fun _ => tick_power M _) (fun i => ?_) ?_ (fun i => ?_)
  · linarith only [adapt_small M x hr hx i,hu]
  · intro i j hij
    have hp := chord_pos (hx.ne hij)
    have ha (k l : Fin n) (hk : l ≠ k) :
        M.guard*(adapt M x r k).val ≤ chord (x k) (x l) / 4 := by
      refine (tick_upper M (mul_pos hr (nearest_pos hx k))).trans ?_
      exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (nearest_nonneg _ _) hu).trans
        (nearest_le x hk)) (by norm_num)
    have hb := ha j i hij
    rw [chord,dist_comm] at hb
    change M.guard*(adapt M x r j).val ≤ chord (x i) (x j)/4 at hb
    exact lt_of_le_of_lt (add_le_add (ha i j hij.symm) hb) (by linarith only [hp])
  refine ⟨i,Finset.mem_univ _,?_⟩
  rw [Function.comp_apply,dist_self,zero_add]
  linarith only [adapt_small M x hr hx i,hr,le_mul_of_one_le_left hr.le hr']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
