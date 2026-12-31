module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Tilt.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! To center the perturbation, distribute a constant shift
uniformly over all rays, including those in the empty sector.
An affine minorant controls the cost of the shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Tilt

open Critical Filter MeasureTheory Real
open Planar.Recovery.Plane (space)

variable {Q P : FieldLaw 2} {X : Field 2 → ℝ} {σ r s : ℝ} {U : Lp ℝ 2 Q.toMeasure}

theorem mean_tame (hσ : 0 < σ) (h : Tame P.toMeasure rate σ X) :
    Tame P.toMeasure rate σ (fun _ => -(∫ w, X w ∂P.toMeasure)) := by
  let m := ∫ w, X w ∂P.toMeasure
  let a := rate * (m/σ)^2
  let b := 2*rate*m/σ^2
  have hi := (square hσ h).integrable (by norm_num)
  have hj : Integrable (fun w => X w - m) P.toMeasure := hi.sub (integrable_const m)
  have hk := (hj.const_mul b).add (integrable_const 1)
  have hl (w) : exp a * (b * (X w-m)+1) ≤ exp (rate*(X w/σ)^2) := by
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos a).le).trans ?_
    rw [← exp_add,exp_le_exp]
    have hh : rate*(X w/σ)^2 - (a+b*(X w-m)) = rate*((X w-m)/σ)^2 := by
      unfold a b
      field_simp
      ring
    exact sub_nonneg.mp (hh.symm ▸ mul_nonneg rate_pos.le (sq_nonneg _))
  have hb := (integral_mono (hk.const_mul (exp a)) h.integrable hl).trans h.bound
  simp only [Pi.add_apply] at hb
  rw [integral_const_mul,integral_add (hj.const_mul b) (integrable_const _),integral_const_mul,
    integral_sub hi (integrable_const m),integral_const,integral_const,probReal_univ,one_smul,
    one_smul,show (∫ w, X w ∂P.toMeasure) = m from rfl,sub_self,mul_zero,zero_add,mul_one] at hb
  refine ⟨aestronglyMeasurable_const,integrable_const _,?_⟩
  rw [integral_const,probReal_univ,one_smul,neg_div,neg_sq]
  exact hb

def translate (U : Lp ℝ 2 Q.toMeasure) (r : ℝ) : Lp ℝ 2 Q.toMeasure :=
  ((Lp.memLp U).add (memLp_const r)).toLp _

theorem translate_ae (U : Lp ℝ 2 Q.toMeasure) (r : ℝ) :
    ⇑(translate U r) =ᵐ[Q.toMeasure] fun w => U w+r := MemLp.coeFn_toLp _

theorem translate_tame (hac : P.toMeasure ≪ Q.toMeasure)
    (h : Tame P.toMeasure rate σ U) (hc : Tame P.toMeasure rate σ (fun _ => r)) :
    Tame P.toMeasure rate (2*σ) (translate U r) :=
  (h.add rate_pos hc).congr (hac.ae_le (translate_ae U r).symm)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {J : space Q →ₗᵢ[ℂ] H}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

theorem translate_action (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (h : RayAction M J U) (r : ℝ) : RayAction M J (translate U r) := by
  intro f k b hf hk hb hl hu
  have hh := h (f := fun x => f (x+r)) (hf.comp (continuous_id.add continuous_const)) hk hb
    (fun x y => by simpa only [add_sub_add_right_eq_sub] using hl (x+r) (y+r)) (fun _ => hu _)
  exact hh.congr ht ((translate_ae U r).symm.fun_comp f)
    (hf.measurable.comp (Lp.stronglyMeasurable _).measurable) (fun _ => hu _)

theorem translate_turn (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (U : Lp ℝ 2 Q.toMeasure) (θ r : ℝ) :
    Lp.compMeasurePreserving _ (ht θ) (translate U r) =
      translate (Lp.compMeasurePreserving _ (ht θ) U) r := by
  refine Lp.ext ((Lp.coeFn_compMeasurePreserving _ (ht θ)).trans
    (((ht θ).quasiMeasurePreserving.ae_eq_comp (translate_ae U r)).trans ?_))
  exact ((Lp.coeFn_compMeasurePreserving U (ht θ)).symm.fun_comp (· + r)).trans
    (translate_ae _ r).symm

theorem translate_total {N : ℕ} (hN : 0 < N) (U : Fin N → Lp ℝ 2 Q.toMeasure) (r : ℝ) :
    Fan.total (fun i => translate (U i) (r/π)) = translate (Fan.total U) r := by
  refine Lp.ext ?_
  filter_upwards [Fan.total_ae (fun i => translate (U i) (r/π)),
    ae_all_iff.mpr fun i => translate_ae (U i) (r/π),translate_ae (Fan.total U) r,Fan.total_ae U]
    with w h₁ h₂ h₃ h₄
  rw [h₁,h₃,h₄]
  simp only [h₂,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_add]
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

theorem Original.translate {V : Lp ℝ 2 Q.toMeasure} (h : Original M J P ht s σ V)
    (hac : P.toMeasure ≪ Q.toMeasure) (hc : Tame P.toMeasure rate σ (fun _ => r/π)) :
    Original M J P ht s (2*σ) (Tilt.translate V r) := by
  intro ε hε
  obtain ⟨N,Y,hN,ha,hb,hd⟩ := h ε hε
  have he : Fan.rotated ht s (fun i => Tilt.translate (Y i) (r/π)) =
      fun i => Tilt.translate (Fan.rotated ht s Y i) (r/π) :=
    funext fun i => translate_turn ht (Y i) (Fan.angle s i) (r/π)
  refine ⟨N,fun i => Tilt.translate (Y i) (r/π),hN,fun i => translate_action ht (ha i) _,?_,?_⟩
  · intro i
    rw [he]
    exact translate_tame hac (hb i) hc
  rw [he,translate_total hN]
  refine le_trans (le_of_eq (congrArg norm ?_)) hd
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (Tilt.translate V r) (Tilt.translate (Fan.total (Fan.rotated ht s Y)) r),
    translate_ae V r,translate_ae (Fan.total (Fan.rotated ht s Y)) r,
    Lp.coeFn_sub V (Fan.total (Fan.rotated ht s Y))] with w h₁ h₂ h₃ h₄
  change (Tilt.translate V r - Tilt.translate (Fan.total (Fan.rotated ht s Y)) r) w = _
  rw [h₁,h₄,Pi.sub_apply,Pi.sub_apply,h₂,h₃,add_sub_add_right_eq_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Tilt
end
