module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Large
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A uniform stretched exponential moment for the information
density across a fixed-ratio gap. The far observation may reach
the boundary of the ambient cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open Finset MeasureTheory StatisticalMechanics Real Prior.Volume Prior.Sheet
open Window.Ramp (neighbor_ball)
open Plane (sample)

variable {m n R : ℕ} {J P T : Finset Site} {c : Site} {Q A B : ℝ}

private theorem band_moment (hq : 0 ≤ Q) :
    ∃ b : ℝ, 0 < b ∧ ∀ {m c R J P T}, Band m c R J P T → Sparse J Q →
      (∫ x, meter (gain m J P T x / b) ∂(sample m).toMeasure) ≤ 5 := by
  obtain ⟨C,hC,hc⟩ := cover
  obtain ⟨D,hd⟩ := price
  obtain ⟨B,hB,hb⟩ := coefficient (show 0 ≤ Q+450 by positivity)
  let K := max (short Q C) (max (C*8^3) (capacity Q * (D*B)))
  let A := 10 + 2*(Grid.count:ℝ)
  have h₁ : short Q C ≤ K := le_max_left ..
  have h₂ : C*8^3 ≤ K := le_trans (le_max_left ..) (le_max_right ..)
  have h₃ : capacity Q * (D*B) ≤ K := le_trans (le_max_right ..) (le_max_right ..)
  have hk : 0 < K := lt_of_lt_of_le (by positivity) h₂
  have ha : 8 ≤ A := by unfold A; linarith only [Nat.cast_nonneg (α := ℝ) Grid.count]
  refine ⟨threshold A K,threshold_pos (by linarith only [ha]) hk,?_⟩
  intro m c R J P T h hs
  refine meter_integral (continuous_gain.div_const _) fun n hn => ?_
  rcases le_total R (2048*n^2) with hr|hr
  · exact h.short_rare hs hn hr hc ha hk h₁
  obtain ⟨w,sp⟩ := spacing hn hr
  exact h.large_rare hs hc hd hb hB.le sp (by unfold A; linarith) hk h₂ h₃

private theorem with_error {f g : Config → ℝ} (ha : 0 < A)
    (hf : Continuous f) (he : Expense (sample m).toMeasure g 2)
    (hh : (∫ x, meter (f x / A) ∂(sample m).toMeasure) ≤ 5) :
    (∫ x, meter ((f x + g x)/(A+2)) ∂(sample m).toMeasure) ≤ 10 := by
  let μ := (sample m).toMeasure
  have hi := integrable (meter_continuous.comp (((hf.add he.continuous).div_const (A+2)))) μ
  have hj := integrable (meter_continuous.comp (hf.div_const A)) μ
  have hk := integrable he.continuous_exp μ
  refine le_trans (integral_mono hi (hj.add ((integrable_const (exp 1)).add hk)) ?_) ?_
  · exact fun x => (meter_average ha two_pos).trans
      (add_le_add le_rfl (meter_of_exp _))
  change (∫ x, meter (f x/A) + (exp 1 + exp (g x/2)) ∂μ) ≤ 10
  have hj' : Integrable (fun x => meter (f x/A)) μ := hj
  have hk' : Integrable (fun x => exp 1 + exp (g x/2)) μ :=
    (integrable_const (exp 1)).add hk
  rw [integral_add hj' hk',
    integral_add (integrable_const _) hk,integral_const,probReal_univ,one_smul]
  exact (add_le_add hh (add_le_add exp_one_lt_three.le he.bound)).trans_eq (by norm_num)

def Fixed (Q B : ℝ) : Prop :=
  ∀ {m : ℕ} {c : Site} {R : ℕ} {J P T : Finset Site}, 0 < R →
    move c (box (4*R)) ⊆ box m → Sparse J Q → J ⊆ box m →
    P ⊆ move c (box R) → T ⊆ box m → Disjoint T (move c (box (2*R))) →
    (∫ x, meter (gain m J P T x / B) ∂(sample m).toMeasure) ≤ 10

theorem fixed (hq : 0 ≤ Q) : ∃ B : ℝ, 0 < B ∧ Fixed Q B := by
  obtain ⟨A,ha,h⟩ := band_moment hq
  refine ⟨A+2,by positivity,?_⟩
  intro m c R J P T hr hm hs hj hp ht hd
  let V := move c (box (R+R/2))
  let N := move c (box (2*R))
  have hn : N ⊆ box m := (cube_mono (by omega)).trans hm
  have hn' : neighborhood V ⊆ N :=
    (neighbor_ball c (R+R/2)).trans (cube_mono (by omega))
  have hv : P ⊆ V := hp.trans (cube_mono (by omega))
  have hp' : P ⊆ N := hp.trans (cube_mono (by omega))
  have hi : Band m c R (J ∩ N) P (N \ V) :=
    ⟨hr,hm,inter_subset_right,hp,sdiff_subset.trans hn,sdiff_disjoint⟩
  have h₁ := negative (J := J ∩ N) (W := J \ N) (inter_subset_right.trans hn) (hp'.trans hn) (sdiff_subset.trans hj)
    (sdiff_disjoint.symm.mono_left hp')
  have h₂ := negative (W := N \ V) (union_subset hj ht) (hp'.trans hn) (sdiff_subset.trans hn)
    (sdiff_disjoint.symm.mono_left hv)
  have he := h₁.add h₂
  rw [one_add_one_eq_two] at he
  have hd' : Disjoint T V := hd.mono_right (cube_mono (by omega))
  have hg (x : Config) : gain m J P T x = gain m (J ∩ N) P (N \ V) x +
      (-gain m (J ∩ N) P (J \ N) x + -gain m (J ∪ T) P (N \ V) x) := by
    rw [gain_split hn' hv hd',add_assoc]
  simp_rw [hg]
  exact with_error ha continuous_gain he (h hi (hs.restrict inter_subset_left))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
