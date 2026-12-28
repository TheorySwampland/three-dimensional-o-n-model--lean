module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Cancellation in the ideal of a moving vector. Uniform invertibility
is needed only at degree zero and follows for all congruent matrices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Asymptotics Finset Meet
open scoped Topology

variable {ι E F G H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {w : ι → ℝ} {f : Family ι E X} {A B : Family ι E (F →L[ℝ] G)}

theorem Modulo.origin_limit {p q : Family ι E F} (h : Modulo l w f p q)
    (hn : ∀ᶠ s in l, 0 ≤ w s) (hw : Tendsto w l (𝓝 0))
    (hf : Tendsto (fun s => origin (f s)) l (𝓝 0)) :
    Tendsto (fun s => origin (p s) - origin (q s)) l (𝓝 0) := by
  obtain ⟨K, hK⟩ := factor_iff.mp ((Modulo.iff_multiple hn).mp h)
  have hb : (fun s => origin (K s)) =O[l] fun _ => (1 : ℝ) := by
    simpa only [pow_zero] using! hK.bounded.term_le 0 (fun _ => (0 : E))
  have hi := apply_bound hb (isBigO_refl (fun s => origin (f s)) l).norm_right
  simp only [one_mul] at hi
  have hj := hK.zero hn 1
  simp only [pow_one] at hj
  have ht := (hj.trans_tendsto hw).add (hi.trans_tendsto
    (show Tendsto (fun s => ‖origin (f s)‖) l (𝓝 0) by simpa only [norm_zero] using hf.norm))
  simpa only [sub_add_cancel, add_zero] using! ht

theorem Nondegenerate.of_limit (h : Nondegenerate l A)
    (he : Tendsto (fun s => origin (A s) - origin (B s)) l (𝓝 0)) :
    Nondegenerate l B := by
  obtain ⟨C, hC, hc⟩ := h
  have ht : Tendsto (fun s => C * ‖origin (A s) - origin (B s)‖) l (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using he.norm.const_mul C
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hc, ht.eventually_le_const (by norm_num : (0 : ℝ) < 1/2)] with t h₁ h₂ x
  have h₃ := (origin (A t) - origin (B t)).le_opNorm x
  rw [sub_apply] at h₃
  have h₄ := (norm_le_norm_sub_add (origin (A t) x) (origin (B t) x)).trans
    (add_le_add_left h₃ _)
  linarith only [h₁ x, mul_le_mul_of_nonneg_left h₄ hC.le,
    mul_le_mul_of_nonneg_right h₂ (norm_nonneg x)]

theorem Nondegenerate.of_modulo (h : Nondegenerate l A) (he : Modulo l w f A B)
    (hn : ∀ᶠ s in l, 0 ≤ w s) (hw : Tendsto w l (𝓝 0))
    (hf : Tendsto (fun s => origin (f s)) l (𝓝 0)) : Nondegenerate l B :=
  h.of_limit (he.origin_limit hn hw hf)

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

theorem Modulo.cancel_right {p q : Family ι E (G →L[ℝ] H)}
    (h : Modulo l w f (p ⋄ A) (q ⋄ A)) (hi : Nondegenerate l A)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ G) (ha : BoundedCoeff l A) :
    Modulo l w f p q := by
  obtain ⟨U, hu, hid⟩ := hi.right hdim ha
  have he (r : Family ι E (G →L[ℝ] H)) : Modulo l w f ((r ⋄ A) ⋄ U) r :=
    ((chain_assoc _ _ _).trans (hid.before _)).modulo _
  exact (he p).symm.trans ((h.before hu).trans (he q))

theorem reverse_factor {u : Family ι E F} {v : Family ι E G}
    (h : Factor l w v u A) (hi : Nondegenerate l A)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ G) (hn : ∀ᶠ s in l, 0 ≤ w s) :
    Modulo l w v u 0 := by
  obtain ⟨U, hu, hid⟩ := hi.left hdim h.bounded
  have he := (factor_iff_close hn).mp h
  have hx : Close l w (apply U v) (apply U (apply A u)) :=
    he.2.right (ContinuousLinearMap.id ℝ (G →L[ℝ] F)) hu
  refine ⟨U, hu, ?_⟩
  rw [sub_zero]
  exact (hx.trans ((chain_apply _ _ _).symm.trans (hid.action _))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
