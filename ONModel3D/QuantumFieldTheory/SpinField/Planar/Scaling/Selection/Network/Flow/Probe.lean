module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Series

/-! The two columns that border the propagators. Their defining series
sum the readings over all possible numbers of marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

namespace Frame.Paid

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {o : F.Tables} {V : Family → ℝ}
    (h : F.Paid N F.bound) (hV : Steady F.cost F.period_pos o V)
include h hV

theorem husks_sum (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) (β : ℝ)
    (he : ∀ n, G.form V n = (F.ratio.val^n)⁻¹ * β^n) (i : Fin F.ends.count) (c : Fin 2) :
    HasSum (fun n => β^n * V (F.pointChain N i c n))
      ((F.husks N G hG).form V (F.sample N i c)) :=
  tally_sum hV (F.husk N) (F.measurable_husk N) F.remain G hG (F.sample N i c)
    (zero_le_one.trans (expense_nonneg _ _)) (h.point i c) β he

theorem crest_sum (i : Fin F.ends.count) :
    HasSum (fun n => V (F.vacantChain i n))
      ((F.crest o i false).form V (vacant,unit)) := by
  have he (n : ℕ) : (F.flat o).form V n = (F.ratio.val^n)⁻¹ * 1^n := by
    rw [one_pow,mul_one]
    rfl
  refine (tally_sum hV (F.crown i) (F.measurable_crown i) Weight.one (F.flat o) rfl
    (vacant,unit) le_rfl (fun n => (h.vacuum i n).trans_eq (mul_one _).symm) 1 he).congr_fun
      fun n => ?_
  rw [one_pow,one_mul]
  rfl

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

omit hV in
theorem fixed_form (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) (a : κ) (c : Fin 2) :
    (F.fixed N G hG).form V (a,c) =
      ∑ i, F.ends.left a i * (F.husks N G hG).form V (F.sample N i c) := by
  unfold fixed Frame.probe Symbol.sum
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  let σ := fun p : κ × Fin 2 => (Frame.rooted (F.sample N i p.2))
  let m := fun p : κ × Fin 2 => F.ends.left p.1 i
  have ht : Weight.trim (F.diagram.pull σ .of_discrete) Weight.one m F.bound (a,c) = F.ends.left a i :=
    Weight.trim_one F.ratio.property F.cost_pos (σ := σ) .of_discrete (u := m) (p := (a,c))
      (h.probe i a c)
  exact congrArg (· * (F.husks N G hG).form V (F.sample N i c)) ht

omit hV in
theorem hollowed_form (o : F.Tables) (a : κ) (c : Fin 1) :
    (F.hollowed o).form V (a,c) =
      ∑ i, F.ends.left a i * (F.crest o i false).form V (vacant,unit) := by
  unfold hollowed Symbol.sum
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  let m := fun p : κ × Fin 1 => F.ends.left p.1 i
  have ht : Weight.trim Weight.one Weight.one m F.bound (a,c) = F.ends.left a i := by
    apply Weight.trim_eq
    change |F.ends.left a i| * 1 * Real.exp (max 0 (0-0)) ≤ F.bound * 1
    rw [sub_zero,max_self,Real.exp_zero,mul_one,mul_one,mul_one]
    exact h.outer i a
  exact congrArg (· * (F.crest o i false).form V (vacant,unit)) ht

theorem fixed_sum (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) (β : ℝ)
    (he : ∀ n, G.form V n = (F.ratio.val^n)⁻¹ * β^n) (a : κ) (c : Fin 2) :
    HasSum (fun n => β^n * ∑ i, F.ends.left a i * V (F.pointChain N i c n))
      ((F.fixed N G hG).form V (a,c)) := by
  rw [h.fixed_form]
  refine (hasSum_sum (s := Finset.univ) (fun i _ =>
    (h.husks_sum hV G hG β he i c).mul_left (F.ends.left a i))).congr_fun fun n => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem hollowed_sum (a : κ) (c : Fin 1) :
    HasSum (fun n => ∑ i, F.ends.left a i * V (F.vacantChain i n))
      ((F.hollowed o).form V (a,c)) := by
  rw [h.hollowed_form]
  exact hasSum_sum (s := Finset.univ) (fun i _ => (h.crest_sum hV i).mul_left (F.ends.left a i))

end Frame.Paid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
