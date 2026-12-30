module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Forest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Tone
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The ordinary words fit a common bounded region up to translation.
Every unit lies above the one-third power of the finest resolution,
provided the depth is a suitable multiple of the graph expense. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry

open Network Diagram Cut
open QFTInfra.Foundation (Point radius)
open Finset
open scoped Classical

variable {s : Shape} {A B ε : ℝ} {x : Data s}
    {u v : Atom s} {w z : Multiset (Atom s)} {t : Point 2} {r : ℝ}

theorem Allowed.node (h : Allowed u) (B : ℝ) (hB : 0 ≤ B) (x : Data s) :
    ∃ i, unit B x u = size B x i ∧ radius (loc B x u - center x i) ≤ 4 * unit B x u := by
  rcases u with i | ⟨i,j,p,k⟩
  · refine ⟨.inl i,rfl,?_⟩
    change radius ((x.1 i).1 - (x.1 i).1) ≤ 4 * (x.1 i).2.1.val
    have hz : radius (0 : Point 2) = 0 := by simp [radius]
    rw [sub_self,hz]
    exact mul_nonneg (by norm_num) (x.1 i).2.1.property.le
  refine ⟨.inr ⟨i,⟨j,h.1⟩⟩,rfl,?_⟩
  have hs : 0 ≤ scale B x i j := mul_nonneg (x.2 i).2.property.le (pow_nonneg hB _)
  rw [loc,center,unit,add_sub_cancel_left,Stress.Geometry.radius_smul hs,mul_comm _ (radius p)]
  exact mul_le_mul_of_nonneg_right h.2 hs

variable {κ : Type} {F : Flow.Frame κ} (t : F.Tone)

abbrev scene (t : F.Tone) := Tree.drawing t.val.val

theorem item (z : Atom (Flow.form (Flow.kinds t.val.val))) (hz : Allowed z) :
    ∃ i : Fin t.val.val.1,
      (t.val.val.2 i).first ≤ unit F.ratio.val (scene t) z ∧
      unit F.ratio.val (scene t) z ≤ (t.val.val.2 i).last F.ratio.val ∧
      radius (loc F.ratio.val (scene t) z - (t.val.val.2 i).center) ≤
        4 * unit F.ratio.val (scene t) z := by
  have hB : 1 ≤ F.ratio.val := one_le_pow₀ F.period_gt.le
  obtain ⟨i,hi,hp⟩ := hz.node F.ratio.val F.ratio.property.le (scene t)
  refine ⟨Flow.owner (Flow.kinds t.val.val) i,?_,?_,?_⟩
  · rw [hi,Flow.size_draw]
    exact le_mul_of_one_le_right (Flow.Item.first_pos _).le (one_le_pow₀ hB)
  · rw [hi]
    exact Flow.size_le (P := Flow.kinds t.val.val) (x := t.val.val.2) hB (fun _ => rfl) i
  rw [Flow.center_draw] at hp
  exact hp

theorem limits (z : Atom (Flow.form (Flow.kinds t.val.val))) (hz : Allowed z) :
    Real.exp (-(Tree.scope F * F.size t)) ≤ unit F.ratio.val (scene t) z ∧
      unit F.ratio.val (scene t) z ≤ F.period := by
  obtain ⟨i,hi,hj,_⟩ := item t z hz
  exact ⟨(Tree.first_lower t i).trans hi,
    hj.trans ((Flow.last_le_breadth _ _ i).trans t.val.property.2.2.le)⟩

theorem diameter (p q : Atom (Flow.form (Flow.kinds t.val.val)))
    (hp : Allowed p) (hq : Allowed q) :
    radius (loc F.ratio.val (scene t) p - loc F.ratio.val (scene t) q) ≤ 9 * F.period := by
  obtain ⟨i,_,_,hi⟩ := item t p hp
  obtain ⟨j,_,_,hj⟩ := item t q hq
  have ht := (Flow.distance_le_breadth F.ratio.val t.val.val.2 i j).trans t.val.property.2.2.le
  let y := loc F.ratio.val (scene t)
  change radius (y p - y q) ≤ _
  rw [radius_distance_comm (loc _ _ q) _] at hj
  linarith only [hi,hj,ht,(limits t p hp).2,(limits t q hq).2,
    radius_triangle (y p) (t.val.val.2 i).center (y q),
    radius_triangle (t.val.val.2 i).center (t.val.val.2 j).center (y q)]

/-- The first depth is independent of the positions and number of
marks. -/
theorem third (F : Flow.Frame κ) :
    ∃ D ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start D (F.size t),
    ∀ p : Atom (Flow.form (Flow.kinds t.val.val)), Allowed p →
      F.period ^ (-(j:ℝ)/3) ≤ unit F.ratio.val (scene t) p := by
  let D := max 1 (3 * Tree.scope F / Real.log F.period)
  refine ⟨D,le_max_left _ _,fun t j hj p hp => ?_⟩
  have hd : 3 * Tree.scope F / Real.log F.period ≤ D := le_max_right _ _
  have h₀ := Real.log_pos F.period_gt
  have ht : 3 * Tree.scope F * F.size t ≤ (j:ℝ) * Real.log F.period := by
    rw [← div_le_iff₀ h₀,mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right hd (F.size_nonneg t)).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (zero_le_one.trans (le_max_left _ _))).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hj)))
  refine le_trans ?_ (limits t p hp).1
  rw [Real.rpow_def_of_pos F.period_pos,Real.exp_le_exp]
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry
end
