module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two representatives of a local vector may differ by a constant and
by finitely many translation differences. Against a centered vector
only the translates at the boundary of the window remain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Real (exp)
open Recovery.Letter (Word)
open scoped Classical InnerProductSpace ENNReal

/-- Equality of two local vectors after removing a constant and
finitely many unit translation differences. -/
def Modulo {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} (hQ : Homogeneous q) (k m : ℕ) (d D : ℝ) (v w : ∀ r, Word A r → ℝ) : Prop :=
  ∃ (c : ℝ) (e : Fin m → Site) (b : Fin m → ∀ r, Word A r → ℝ),
    (∀ a, ‖e a‖ ≤ 1) ∧ (∀ a, Decays q (2*k) d D (b a)) ∧
    summed q v = summed q w + c • (Hilbert.tests q).one +
      ∑ a, (translate hQ (e a) (summed q (b a))-summed q (b a))

section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}

omit [Fintype A] [MeasurableSingletonClass A] in
private theorem translate_size (hQ : Homogeneous q) (u : Site) (f : Hilbert q) :
    ‖translate hQ u f‖ = ‖f‖ := by
  have h := Meet.Restart.Layer.translate_norm hQ u f 2
  have he (g : Hilbert q) : lpNorm g ((2:ℕ):ℝ≥0∞) q.toMeasure = ‖g‖ := by
    rw [← toReal_eLpNorm]
    exact (Lp.norm_def g).symm
  rwa [he,he] at h

private theorem expand_cutoff (hQ : Homogeneous q) (f : ∀ r, Word A r → ℝ) (n : ℕ) :
    (Hilbert.tests q).expand (box n) (energy f n) =
      ∑ u ∈ box (3*n/4), translate hQ u (cutoff q f n) := by
  rw [expand_energy hQ,sum_comm]
  refine sum_congr rfl fun u _ => ?_
  unfold cutoff
  rw [map_sum]
  rfl


/-- The abstract telescoping step for one centered vector. -/
theorem telescope (hQ : Homogeneous q) {k m n : ℕ} {d D T B : ℝ} (hd : 0 < d)
    (hk : 1 ≤ k) (hD : 0 ≤ D) (hT : 0 ≤ T) (hB : 0 ≤ B) (Φ : Hilbert q) (hΦ : ‖Φ‖ ≤ 2*T)
    (hone : ⟪Φ,(Hilbert.tests q).one⟫_ℝ = 0) {v w : ∀ r, Word A r → ℝ}
    (hv : Decays q (2*k) d D v) (hw : Decays q (2*k) d D w)
    {c : ℝ} {e : Fin m → Site} {b : Fin m → ∀ r, Word A r → ℝ}
    (hb : ∀ a, Decays q (2*k) d D (b a))
    (he : summed q v = summed q w + c • (Hilbert.tests q).one +
      ∑ a, (translate hQ (e a) (summed q (b a))-summed q (b a)))
    (hedge : ∀ a u, (u ∈ box (3*n/4) ∧ u-e a ∉ box (3*n/4)) ∨
      (u ∉ box (3*n/4) ∧ u-e a ∈ box (3*n/4)) →
        |⟪Φ,translate hQ u (cutoff q (b a) n)⟫_ℝ| ≤ B) :
    |⟪Φ,(Hilbert.tests q).expand (box n) (energy v n)⟫_ℝ -
      ⟪Φ,(Hilbert.tests q).expand (box n) (energy w n)⟫_ℝ| ≤
      (box (3*n/4)).card*((2+2*m)*(2*T*(D*exp (-(d*(n/16+1:ℕ))))))+
        m*(2*(box (3*n/4)).card*B) := by
  let U := box (3*n/4)
  let δ := D*exp (-(d*(n/16+1:ℕ)))
  have hδ : 0 ≤ δ := mul_nonneg hD (Real.exp_nonneg _)
  let τ := translate hQ
  let R (f : ∀ r, Word A r → ℝ) := summed q f-cutoff q f n
  have hR {f : ∀ r, Word A r → ℝ} (hf : Decays q (2*k) d D f) : ‖R f‖ ≤ δ :=
    cutoff_error hd hk hf n
  let g (a : Fin m) (u : Site) := ⟪Φ,τ u (cutoff q (b a) n)⟫_ℝ
  let E := R w-R v+∑ a, (τ (e a) (R (b a))-R (b a))
  have hE : ‖E‖ ≤ (2+2*m)*δ := by
    refine (norm_add_le _ _).trans ?_
    have h₁ : ‖R w-R v‖ ≤ 2*δ :=
      (norm_sub_le _ _).trans ((add_le_add (hR hw) (hR hv)).trans_eq (two_mul δ).symm)
    have h₂ : ‖∑ a, (τ (e a) (R (b a))-R (b a))‖ ≤ m*(2*δ) := by
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (2*δ) fun a _ => ?_).trans_eq ?_)
      · refine (norm_sub_le _ _).trans ((add_le_add ?_ (hR (hb a))).trans_eq (two_mul δ).symm)
        exact (translate_size hQ _ _).trans_le (hR (hb a))
      · rw [card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have hcut : cutoff q v n-cutoff q w n = c • (Hilbert.tests q).one +
      ∑ a, (τ (e a) (cutoff q (b a) n)-cutoff q (b a) n) + E := by
    have h₀ (f : ∀ r, Word A r → ℝ) : cutoff q f n = summed q f-R f := (sub_sub_cancel _ _).symm
    have h₁ : ∑ a, (τ (e a) (cutoff q (b a) n)-cutoff q (b a) n) =
        ∑ a, (τ (e a) (summed q (b a))-summed q (b a))-
          ∑ a, (τ (e a) (R (b a))-R (b a)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [h₀ (b a),map_sub]
      abel
    rw [h₁,h₀ v,h₀ w,he]
    unfold E τ
    abel
  have hu (u : Site) : ⟪Φ,τ u (cutoff q v n-cutoff q w n)⟫_ℝ =
      ∑ a, (g a (u+e a)-g a u)+⟪Φ,τ u E⟫_ℝ := by
    rw [hcut,map_add,map_add,map_smul,map_sum,inner_add_right,inner_add_right,inner_smul_right,
      show τ u (Hilbert.tests q).one = (Hilbert.tests q).one from
        Meet.Restart.Layer.translate_one hQ u,hone,mul_zero,zero_add,inner_sum]
    refine congrArg (· + ⟪Φ,τ u E⟫_ℝ) (sum_congr rfl fun a _ => ?_)
    rw [map_sub,inner_sub_right]
    unfold g
    have ht : τ (u+e a) (cutoff q (b a) n) = τ u (τ (e a) (cutoff q (b a) n)) := by
      unfold τ
      rw [Meet.Restart.Layer.translate_add,ContinuousLinearMap.comp_apply]
    rw [ht]
  have hs : ⟪Φ,(Hilbert.tests q).expand (box n) (energy v n)⟫_ℝ -
      ⟪Φ,(Hilbert.tests q).expand (box n) (energy w n)⟫_ℝ =
      ∑ u ∈ U, ⟪Φ,τ u E⟫_ℝ+∑ a, ∑ u ∈ U, (g a (u+e a)-g a u) := by
    rw [← inner_sub_right,expand_cutoff hQ,expand_cutoff hQ,← sum_sub_distrib,inner_sum,
      sum_comm (s := univ),← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← map_sub]
    exact (hu u).trans (add_comm _ _)
  rw [hs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _
      ((2+2*m)*(2*T*δ)) fun u _ => ?_).trans_eq (nsmul_eq_mul _ _))
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [translate_size]
    exact (mul_le_mul hΦ hE (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _
      (2*U.card*B) fun a _ => ?_).trans_eq (by
        rw [card_univ,Fintype.card_fin,nsmul_eq_mul]))
    exact shift_sum U (e a) (g a) (fun u h₁ h₂ => hedge a u (.inl ⟨h₁,h₂⟩))
      (fun u h₁ h₂ => hedge a u (.inr ⟨h₁,h₂⟩)) hB

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
end
