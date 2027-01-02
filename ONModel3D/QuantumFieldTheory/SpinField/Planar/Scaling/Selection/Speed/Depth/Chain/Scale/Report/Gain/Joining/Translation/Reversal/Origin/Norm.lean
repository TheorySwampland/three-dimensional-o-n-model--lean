module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Activity

/-! Estimate each initial marked row with a fixed exponential base, uniformly in the word and the finite region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

variable {A : Type} [Fintype A]
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (c : ↥X → A)

variable {K C L A₀ α : ℝ}

theorem labelled_bound (h : Seed.Rows S J U W K C t) (hx : X.Nonempty)
    (ht : t ≠ 0) (hv : ‖v‖ ≤ L * ‖t‖)
    (ha : Seed.allowance θ (K+C) ≤ A₀) (hl : max 1 L ≤ A₀) (l : ℕ) :
    ‖labelledSource S v J U W t c l‖ ≤ A₀^(X.card+l) := by
  have hp : ‖((1,t⁻¹ • v) : ℝ × V)‖ ≤ A₀ := by
    rw [Prod.norm_def,norm_one,norm_smul,norm_inv]
    refine max_le ((le_max_left _ _).trans hl) ?_
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr ht)]
    exact hv.trans ((mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hl)
      (norm_nonneg _)).trans_eq (mul_comm ..))
  have hK := h.bound.one
  have hb : 0 ≤ Seed.allowance θ (K+C) :=
    mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (zero_le_one.trans hK)
  unfold labelledSource
  refine ((Seed.polynomial (Seed.augment S) (Seed.augmented J U W t) W c l).le_opNorm
    (fun _ => (1,t⁻¹ • v))).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin,pow_add]
  exact mul_le_mul ((h.bound.polynomial_bound hx c l).trans
    (pow_le_pow_left₀ hb ha _)) (pow_le_pow_left₀ (norm_nonneg _) hp _)
    (pow_nonneg (norm_nonneg _) _) (pow_nonneg (hb.trans ha) _)

theorem labelled_summable (h : Seed.Rows S J U W K C t) (hx : X.Nonempty)
    (hb : Seed.allowance θ (K+C) ≤ B) (hv : ‖v‖ ≤ L * ‖t‖)
    (hs : Seed.Small A (Acceleration.Start.factor B (θ.val-η.val)) (max 1 L) α t)
    (ht : t ≠ 0) :
    Summable fun n => ‖t^n • Seed.project F u r X
      ((marked D).reverse (labelledSource S v J U W t c) n)‖ := by
  have hr := Seed.initial_registered (Seed.augment S) (Seed.augmented J U W t) W D c
  have hc := h.bound.cost hx D hb c
  have hz := Seed.joint_size (Seed.joint_size hv)
  have hf := Seed.factor_nonneg (Acceleration.Start.factor_one D.one (sub_pos.mpr D.room))
  have h₀ := (mul_le_mul_of_nonneg_left hz hf).trans hs.1
  refine (Seed.absolute hr hc h₀).1.congr fun n => ?_
  rw [labelled_degree D S v J U W t c ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
