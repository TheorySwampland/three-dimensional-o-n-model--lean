module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Harmonic.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Harmonic approximation of the underlying letter probabilities leaves
the two sine marks intact. The mixture preserves the pointwise error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Recovery.Letter Recovery.Layer.Match
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] {C η : ℝ}

theorem approximate (e : Tag.Gain) (R : Tag.Vector I → Law A) (freq : ℝ)
    (hR : Draw.Stable R C) (hη : 0 < η) :
    ∃ (n : ℕ) (s : ℝ), 0 < n ∧ 0 < s ∧ ∀ x,
      Draw.variation (Tag.channel e R freq x) (Tag.channel e (Harmonic.rule R n s) freq x) ≤
        η * (1 + ‖x‖) := by
  obtain ⟨n, s, hn, hs, h⟩ := Harmonic.approximate R hR.nonneg hR.bound hη
  let T := Harmonic.rule R n s
  have hT (y : Tag.Vector I) : Draw.variation (R y) (T y) ≤ η * (1 + ‖y‖) := by
    simpa only [T, Draw.variation, abs_sub_comm] using h y
  refine ⟨n, s, hn, hs, fun x => ?_⟩
  let y := Tag.source x
  let M := e.law freq (Tag.extra x)
  have hy : ‖y‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    norm_le_pi_norm x (some i.1, i.2)
  have hm : Draw.variation M M = 0 := by simp [Draw.variation]
  change Draw.variation ((e.mix (R 0) (R y)).pair M) ((e.mix (T 0) (T y)).pair M) ≤ _
  refine (Tag.distance_pair _ _ _ _).trans ?_
  change Draw.variation (e.mix (R 0) (R y)) (e.mix (T 0) (T y)) + Draw.variation M M ≤ _
  rw [hm, add_zero]
  have he : 0 ≤ 1 - e.val := by linarith only [e.lt]
  have hmix : Draw.variation (e.mix (R 0) (R y)) (e.mix (T 0) (T y)) ≤
      (1 - e.val) * Draw.variation (R y) (T y) + e.val * Draw.variation (R 0) (T 0) := by
    simp only [Draw.variation, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [Tag.Gain.mix, add_sub_add_comm, ← mul_sub]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg he, abs_of_pos e.pos])
  have h₁ : Draw.variation (R y) (T y) ≤ η * (1 + ‖x‖) :=
    (hT y).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hy) hη.le)
  have h₀ : Draw.variation (R 0) (T 0) ≤ η * (1 + ‖x‖) :=
    (hT 0).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (by simp)) hη.le)
  refine hmix.trans ((add_le_add (mul_le_mul_of_nonneg_left h₁ he)
    (mul_le_mul_of_nonneg_left h₀ e.pos.le)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
end
