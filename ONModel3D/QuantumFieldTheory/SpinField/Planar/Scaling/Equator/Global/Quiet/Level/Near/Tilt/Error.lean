module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Tilt.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Bound.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Estimate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Bound.Sector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Remove a sector or cap a finite family of readings in the
background law. Only the sector estimate uses the full norm of
the final state, via the tilted exponential estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Tilt

open Critical Filter MeasureTheory Real
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Strong.Magnetic (info)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_twice)
open Fan (cap total capCost height mass height_pos)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q P : FieldLaw 2} {J : space Q →ₗᵢ[ℂ] H} {u v y : Field 2 → ℝ}
    {he : MemLp (fun w => exp (y w)) 2 Q.toMeasure}
    {A B s k : ℝ}

private theorem reflect (hm : MeasurePreserving zeroMirror P.toMeasure P.toMeasure)
    {g f : Field 2 → ℝ} (hg : ∀ w, 0 ≤ g w) (hs : ∀ w, g (zeroMirror w) = g w)
    (hi : Integrable (fun w => g w * f w ^ 2) P.toMeasure) :
    (∫ w, g w * (f (zeroMirror w) * f w) ∂P.toMeasure) ≤
      ∫ w, g w * f w ^ 2 ∂P.toMeasure := by
  let U := fun w => g w * f w ^ 2
  have hu : Integrable (U ∘ zeroMirror) P.toMeasure := hm.integrable_comp_of_integrable hi
  have he : (∫ w, (U ∘ zeroMirror) w ∂P.toMeasure) = ∫ w, U w ∂P.toMeasure := by
    have hi' : AEStronglyMeasurable U (P.toMeasure.map zeroMirror) := by
      rw [hm.map_eq]
      exact hi.aestronglyMeasurable
    have h := integral_map hm.measurable.aemeasurable hi'
    rw [hm.map_eq] at h
    exact h.symm
  by_cases hv : Integrable (fun w => g w * (f (zeroMirror w) * f w)) P.toMeasure
  · refine (integral_mono hv ((hu.add hi).div_const 2) (fun w => ?_)).trans_eq ?_
    · change _ ≤ (g (zeroMirror w) * f (zeroMirror w) ^ 2 + g w * f w ^ 2) / 2
      rw [hs]
      linarith only [mul_nonneg (hg w) (sq_nonneg (f (zeroMirror w)-f w))]
    rw [integral_div]
    simp only [Pi.add_apply]
    rw [integral_add hu hi,he]
    exact add_self_div_two _
  rw [integral_undef hv]
  exact integral_nonneg fun w => mul_nonneg (hg w) (sq_nonneg _)

theorem compare (h : Law J P y) (hz : J (expVector he) ≠ 0)
    (hu : MemLp (fun w => exp (y w) * exp (u w)) 2 Q.toMeasure)
    (hv : MemLp (fun w => exp (y w) * exp (v w)) 2 Q.toMeasure)
    (hf : AEStronglyMeasurable[info future] u Q.toMeasure)
    (hg : AEStronglyMeasurable[info future] v Q.toMeasure)
    (hi : Integrable (fun w => (exp (u w) - exp (v w))^2) P.toMeasure) :
    ‖wave J he hu - wave J he hv‖^2 ≤ ∫ w, (exp (u w) - exp (v w))^2 ∂P.toMeasure := by
  rw [wave_sub_sq h hz hu hv hf hg]
  simpa only [one_mul] using reflect h.mirror (g := fun _ => 1)
    (f := fun w => exp (u w) - exp (v w)) (fun _ => zero_le_one) (fun _ => rfl)
    (by simpa only [one_mul] using hi)

theorem sector (h : Law J P y) (hz : J (expVector he) ≠ 0)
    (hu : MemLp (fun w => exp (y w) * exp (u w)) 2 Q.toMeasure)
    (hv : MemLp (fun w => exp (y w) * exp (v w)) 2 Q.toMeasure)
    (hf : AEStronglyMeasurable[info future] u Q.toMeasure)
    (hg : AEStronglyMeasurable[info future] v Q.toMeasure)
    (hA : 1 ≤ A) (hB : 0 < B) (hs : 0 < s) (hs' : 4*(A^2*s) ≤ 1)
    (hn : 1 ≤ ‖wave J he hu‖) (ht : Tame P.toMeasure rate (A*B) u)
    (hd : Tame P.toMeasure rate (A*s*B) (u-v)) :
    ‖wave J he hu - wave J he hv‖ ≤
      4 * exp ((2 + 5*B^2/(2*rate))/2) * (A^2*s) * ‖wave J he hu‖ := by
  let g := fun w => exp (u (zeroMirror w) + u w)
  let f := fun w => 1 - exp (-(u-v) w)
  have hA' := zero_lt_one.trans_le hA
  have h₁ := (ht.comp h.mirror).add rate_pos ht
  have h₂ : (∫ w, g w ∂P.toMeasure) = ‖wave J he hu‖^2 := (wave_sq h hz hu hf).symm
  obtain ⟨hi,hb⟩ := h₁.tilt_error hd rate_pos (by positivity) (by positivity)
    (h₂.symm ▸ one_le_pow₀ hn (n := 2)) (one_le_pow₀ hA) (by positivity) hs' (ratio_estimate hA hs B)
  have h₃ := reflect h.mirror (g := g) (f := f) (fun _ => (exp_pos _).le)
    (fun w => by simp only [g,zeroMirror_twice,add_comm]) hi
  have he' (w) : exp (u w) - exp (v w) = exp (u w) * f w := by
    unfold f
    rw [mul_sub,mul_one,← exp_add,Pi.sub_apply,show u w + -(u w - v w) = v w by ring]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [wave_sub_sq h hz hu hv hf hg]
  refine (integral_congr_ae (g := fun w => g w * (f (zeroMirror w)*f w)) ?_).le.trans
    (h₃.trans (hb.trans ?_))
  · exact .of_forall fun w => by dsimp only; rw [he',he']; unfold g; rw [exp_add]; ring
  · change 16 * (A^2*s)^2 * _ * (∫ w, g w ∂P.toMeasure) ≤ _
    rw [h₂]
    simp only [mul_pow]
    rw [sq (exp _),← exp_add,add_halves]
    exact le_of_eq (by ring)

theorem capped {N : ℕ} {σ : ℝ} {U : Fin N → Lp ℝ 2 P.toMeasure} {V : Lp ℝ 2 P.toMeasure}
    (hN : 0 < N) (hσ : 0 < σ) (hk : 1 ≤ k) (hl : 0 ≤ height σ k)
    (hU : ∀ i, Tame P.toMeasure rate σ (U i)) (hV : Tame P.toMeasure rate σ V)
    (he : ‖V - Fan.total U‖ ≤ exp (mass σ - height σ k)) :
    let w := Fan.total (fun i => Fan.cap hl (U i))
    Integrable (fun x => (exp (V x) - exp (w x))^2) P.toMeasure ∧
      (∫ x, (exp (V x) - exp (w x))^2 ∂P.toMeasure) ≤ (capCost / k)^2 := by
  intro w
  have hp := zero_lt_one.trans_le hk
  have hπ : σ ≤ π * σ := le_mul_of_one_le_left hσ.le (by linarith only [pi_gt_three])
  have hb : σ^2/(2*rate) ≤ mass σ :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hσ.le hπ 2) (mul_pos two_pos rate_pos).le
  have hd : ‖V - w‖ ≤ (1+2*π) * exp (mass σ - height σ k) := by
    refine (norm_sub_le_norm_sub_add_norm_sub V (Fan.total U) w).trans ?_
    rw [add_mul,one_mul]
    exact add_le_add he ((Fan.total_cap_le hN hl hσ hU).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub hb le_rfl)) (by positivity)))
  have hW := Fan.total_cap_tame hN hl hU
  refine ⟨((hV.exp_mem rate_pos hσ).sub (hW.exp_mem rate_pos (by positivity))).integrable_sq,?_⟩
  rw [← Fan.shift_error σ hp]
  refine Tame.compare rate_pos (mul_pos pi_pos hσ) (hV.mono rate_pos hσ hπ) hW
    ((Lp.memLp V).sub (Lp.memLp w)) (by positivity) ?_
  rw [← norm_sq_sub_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) hd 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Tilt
end
