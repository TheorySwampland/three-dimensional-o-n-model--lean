module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A single uniform branch estimate controls both weighted histories. The repeated zero coordinate is fixed by the same match used for analytic inversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Asymptotics Meet Network Resolve Selection.Path Selection.Path.Series
open Exterior (matched)
open scoped Topology

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ℕ} {w : ℕ → ℝ}
    {P Q R S : Family ℕ X (Both E)}

theorem close (hw : PositiveScale l w)
    (hm : ∀ n, ∀ᶠ s in l, ∀ x, matched ((P-Q) s n (fun _ => x)))
    (hp : ∀ n M : ℕ, ∀ᶠ s in l, ∀ x t, ‖branch t ((P-Q) s n (fun _ => x))‖ ≤
      w s^M * ‖x‖^n) : Close l w P Q := by
  intro n M
  have h := (hm n).and ((hp n M).and hw.pos)
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  refine IsBigO.of_bound 1 ?_
  filter_upwards [ht.eventually h] with z hz
  have hw' : 0 < w z.1 := hz.2.2
  have hc := Exterior.sync_bound ((P-Q) z.1 n (fun _ => z.2))
    (by positivity : 0 ≤ w z.1^M * ‖z.2‖^n) (hz.2.1 z.2)
  rw [Exterior.sync_fixed (hz.1 _)] at hc
  rw [one_mul,Real.norm_of_nonneg (by positivity)]
  exact hc

def Outside (l : Filter ℕ) (w : ℕ → ℝ) (P : Family ℕ X (Both E)) : Prop :=
  ∀ n M : ℕ, ∀ᶠ B : ℝ in atTop, ∀ᶠ s in l, ∀ x (t : ℤ),
    B * window w s < |(t:ℝ)| → ‖branch t (P s n (fun _ => x))‖ ≤ w s^M * ‖x‖^n

def Inside (l : Filter ℕ) (w : ℕ → ℝ) (P : Family ℕ X (Both E)) : Prop :=
  ∀ n M : ℕ, ∀ᶠ B : ℝ in atTop, ∀ᶠ s in l, ∀ x (t : ℤ),
    |(t:ℝ)| ≤ B * window w s → ‖branch t (P s n (fun _ => x))‖ ≤ w s^M * ‖x‖^n

theorem from_window (hw : PositiveScale l w)
    (hm : ∀ n, ∀ᶠ s in l, ∀ x, matched ((P-Q+R-S) s n (fun _ => x)))
    (hp : Outside l w P) (hq : Outside l w Q) (hr : Outside l w R) (hs : Outside l w S)
    (hi : Inside l w (P-Q+R-S)) : Close l w (P-Q+R) S := by
  refine close hw hm ?_
  intro n M
  obtain ⟨B,hB,h₁,h₂,h₃,h₄⟩ := ((hi n M).and ((hp n (M+1)).and
    ((hq n (M+1)).and ((hr n (M+1)).and (hs n (M+1)))))).exists
  filter_upwards [hB,h₁,h₂,h₃,h₄,hw.pos,hw.zero.eventually_le_const
    (by norm_num : (0:ℝ) < 1/4)] with s h₀ h₁ h₂ h₃ h₄ hw' ha x t
  rcases le_or_gt |(t:ℝ)| (B * window w s) with ht | ht
  · exact h₀ x t ht
  have h₅ : 4 * (w s^(M+1) * ‖x‖^n) ≤ w s^M * ‖x‖^n := by
    rw [pow_succ,← mul_assoc,mul_left_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (by linarith only [ha])) (by positivity)
  simp only [Pi.sub_apply,Pi.add_apply,FormalMultilinearSeries.sub_apply,
    FormalMultilinearSeries.add_apply,_root_.sub_apply,_root_.add_apply,map_sub,map_add]
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (h₁ x t ht) (h₂ x t ht))) (h₃ x t ht))) (h₄ x t ht)).trans
      (by linarith only [h₅]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
