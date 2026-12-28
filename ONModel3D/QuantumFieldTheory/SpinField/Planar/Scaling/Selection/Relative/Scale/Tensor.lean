module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scale.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Majorant
public import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Canonical symmetric Taylor tensors, normalized by factorials.
A geometric estimate for any representing series controls this
canonical choice even if the representing tensors are not symmetric. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Strip

open Filter Selection.Scale
open scoped Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {o : X} {L B : ℝ}

def tensor (f : X → Y) (o : X) (t : List X) : Y :=
  (t.length.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ t.length f o t.get

structure Geometric (f : X → Y) (o : X) (L B : ℝ) : Prop where
  analytic : AnalyticAt ℝ f o
  bound : ∀ n, ‖iteratedFDeriv ℝ n f o‖ ≤ n.factorial * B * L^n

omit [NormedSpace ℝ X] in
theorem weight_eq (L : ℝ) (t : List X) :
    weight L t = L ^ t.length * ∏ i : Fin t.length, ‖t.get i‖ := by
  have he : (t.map (fun x => ‖x‖)).prod = ∏ i : Fin t.length, ‖t.get i‖ := by
    conv_lhs => rw [← List.ofFn_get t,List.map_ofFn,List.prod_ofFn]
    rfl
  rw [← he]
  clear he
  induction t with
  | nil => simp [weight]
  | cons u t ih =>
    rw [weight,ih,List.length_cons,List.map_cons,List.prod_cons,pow_succ]
    ring

theorem Geometric.tensor_bound (h : Geometric f o L B) (t : List X) :
    ‖tensor f o t‖ ≤ B * weight L t := by
  rw [tensor,norm_smul,Real.norm_of_nonneg (by positivity),weight_eq,inv_mul_le_iff₀ (by positivity)]
  refine ((iteratedFDeriv ℝ t.length f o).le_opNorm _).trans ?_
  exact (mul_le_mul_of_nonneg_right (h.bound _) (by positivity : 0 ≤ ∏ i, ‖t.get i‖)).trans_eq
    (by ring)

variable [CompleteSpace Y]

theorem derivative_bound {p : FormalMultilinearSeries ℝ X Y}
    (hp : HasFPowerSeriesAt f p o) (n : ℕ) :
    ‖iteratedFDeriv ℝ n f o‖ ≤ n.factorial * ‖p n‖ := by
  obtain ⟨r,hr⟩ := hp
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [hr.iteratedFDeriv_eq_sum_of_completeSpace]
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v i‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
      refine ((p n).le_opNorm _).trans_eq ?_
      exact congrArg (‖p n‖ * ·) (Equiv.prod_comp σ (fun i => ‖v i‖))
    _ = _ := by simp [Fintype.card_perm,mul_assoc]

theorem of_series {p : FormalMultilinearSeries ℝ X Y}
    (hp : HasFPowerSeriesAt f p o) (hb : ∀ n, ‖p n‖ ≤ B * L^n) :
    Geometric f o L B := by
  refine ⟨hp.analyticAt,fun n => (derivative_bound hp n).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb _) (by positivity)

omit [CompleteSpace Y] in
theorem positive_degree {ρ : ℝ} (hρ : 0 < ρ) (hL : 1 ≤ L) (hr : (2*ρ)⁻¹ ≤ L)
    (hB : 0 ≤ B) {p : FormalMultilinearSeries ℝ X Y}
    (hp : ∀ n : ℕ, ‖p (n+1)‖ * (2*ρ)^n ≤ B)
    (n : ℕ) (hn : 0 < n) : ‖p n‖ ≤ B * L^n := by
  obtain _|n := n
  · omega
  have ht : ‖p (n+1)‖ ≤ B * ((2*ρ)⁻¹)^n := by
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact hp n
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ hB)
  exact (pow_le_pow_left₀ (by positivity) hr n).trans (pow_le_pow_right₀ hL (Nat.le_succ _))

theorem of_majorant {ρ : ℝ} (h : Chart.Majorant f o ρ B) (h₀ : ‖f o‖ ≤ B)
    (hρ : 0 < ρ) (hL : 1 ≤ L) (hr : (2*ρ)⁻¹ ≤ L) : Geometric f o L B := by
  obtain ⟨p,hp,hb⟩ := h
  refine ⟨hp.analyticAt,fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    simpa only [norm_iteratedFDeriv_zero,Nat.factorial_zero,Nat.cast_one,one_mul,pow_zero,
      mul_one] using h₀
  refine (derivative_bound hp.hasFPowerSeriesAt n).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (positive_degree hρ hL hr ((norm_nonneg _).trans h₀)
    hb n (Nat.pos_of_ne_zero hn)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Strip
end
