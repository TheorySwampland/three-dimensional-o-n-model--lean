module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Widen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Restriction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The extra width absorbs every unobserved graph. On a fixed logarithmic
window only the measured scalar rows need to be compared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move
open Real (exp)
open scoped Topology

variable {X Y E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem fixed_row (L : E →L[ℝ] V) (G : Family ℕ X (Y →L[ℝ] E))
    (s n : ℕ) (x : X) :
    (fixed X L ⋄ G) s n (fun _ => x) = L.comp (G s n (fun _ => x)) := by
  rw [chain,Series.diag,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos n)),Nat.sub_zero]
  · rfl
  intro j _ hj
  rw [fixed,constFormalMultilinearSeries_apply_of_ne_zero hj,_root_.zero_apply,
    map_zero,_root_.zero_apply]

variable {κ : Type*} {F : Flow.Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {G : Family ℕ X (Y →L[ℝ] Table.Map F.Tone)} {u v : ℝ}

def OnGraphs (l : Filter ℕ) (w : ℕ → ℝ) (F : Flow.Frame κ)
    (G : Family ℕ X (Y →L[ℝ] Table.Map F.Tone)) : Prop :=
  ∀ n N b : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x : X) (y : Y) t, F.size t ≤ b * window w s →
    |G s n (fun _ => x) y t| ≤ C * ‖w s^N * ‖x‖^n‖ * ‖y‖

theorem rest (hw : PositiveScale l w) (hu : u < v) (hg : BoundedCoeff l G)
    (n N : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x : X) (y : Y) t,
      b * window w s ≤ F.size t →
      |F.widen u v (G s n (fun _ => x) y) t| ≤ C * ‖w s^N * ‖x‖^n‖ * ‖y‖ := by
  obtain ⟨A,hA,ha⟩ := (hg n).exists_pos
  filter_upwards [hw.decay (J := fun b s => b * window w s) (sub_pos.mpr hu)
    (fun _ _ => le_rfl) N] with b hb
  obtain ⟨B,hB,hb'⟩ := hb.exists_pos
  refine ⟨B*A,(mul_pos hB hA).le,?_⟩
  filter_upwards [ha.bound,hb'.bound] with s hs ht x y t h
  rw [norm_one,mul_one] at hs
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at ht
  have he := (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h
    (neg_nonpos.mpr (sub_nonneg.mpr hu.le)))).trans ht
  have hf := (G s n).le_of_opNorm_le hs (fun _ => x)
  simp only [prod_const,card_univ,Fintype.card_fin] at hf
  have hv := (Table.norm_eval_le (G s n (fun _ => x) y) t).trans
    ((G s n (fun _ => x)).le_of_opNorm_le hf y)
  have heq : F.widen u v (G s n (fun _ => x) y) t =
      exp (-(v-u) * F.size t) * G s n (fun _ => x) y t :=
    Table.relax_apply_of_le F.size F.size_nonneg F.measurable_tone hu.le _ _
  refine (congrArg abs heq).le.trans ?_
  rw [abs_mul,abs_of_pos (Real.exp_pos _),← Real.norm_eq_abs]
  refine (mul_le_mul he hv (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) n)]
  ring

theorem OnGraphs.close (h : OnGraphs l w F G) (hw : PositiveScale l w)
    (hu : u < v) (hg : BoundedCoeff l G) :
    Close l w (fixed X (F.widen u v) ⋄ G) 0 := by
  intro n N
  obtain ⟨b,A,hA,ha⟩ := (rest hw hu hg n N).exists
  obtain ⟨B,hB,hb⟩ := h n N b
  have hl : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  refine IsBigO.of_bound (max A B) ?_
  filter_upwards [hl.eventually ha,hl.eventually hb] with z hz hy
  rcases z with ⟨s,x⟩
  rw [Pi.zero_apply,FormalMultilinearSeries.zero_apply,_root_.zero_apply,sub_zero,fixed_row]
  have hc : 0 ≤ max A B := hA.trans (le_max_left ..)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc (norm_nonneg _))
  intro y
  apply (Table.norm_le (mul_nonneg (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _))).mpr
  intro t
  rw [ContinuousLinearMap.comp_apply,Real.norm_eq_abs]
  rcases le_total (b * window w s) (F.size t) with hi|hi
  · exact (hz x y t hi).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)) (norm_nonneg _))
  have he : exp (-(v-u) * F.size t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sub_nonneg.mpr hu.le)) (F.size_nonneg t))
  rw [Flow.Frame.widen,Table.relax_apply_of_le _ _ _ hu.le,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans ((hy x y t hi).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right ..) (norm_nonneg _)) (norm_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
