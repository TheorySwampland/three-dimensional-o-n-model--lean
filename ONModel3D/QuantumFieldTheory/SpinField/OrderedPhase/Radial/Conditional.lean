module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Average
import Mathlib.Tactic.Ring

/-! Conditional association at fixed radii, as in embedding/association/longitudinal.md,
lines 33–38 and 50–64, and continuity/small.md, lines 68–96. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Graph

open MeasureTheory Critical.AxialComparison
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E]

section
variable (P : Sector) (x y : E → V) {J : E → ℝ} {h : V → ℝ}

private theorem average_const (hJ : 0 ≤ J) (hh : 0 ≤ h) (u : V → I) (r : ℝ) :
    average P.μ P.dir x y J h (fun _ => r) u = r := by
  have hp := (P.good x y hJ hh).partition.pos u
  rw [average, integral_const_mul]
  exact mul_div_cancel_right₀ _ hp.ne'

private theorem average_scale (u : V → I) (r : ℝ) (F : (V → P.Ω) → ℝ) :
    average P.μ P.dir x y J h (fun a => r * F a) u =
      r * average P.μ P.dir x y J h F u := by
  simp only [average, mul_assoc, integral_const_mul, mul_div_assoc]

private theorem average_linear (u : V → I) (r t : ℝ) {F G : (V → P.Ω) → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    average P.μ P.dir x y J h (fun a => r * F a + t * G a) u =
      r * average P.μ P.dir x y J h F u + t * average P.μ P.dir x y J h G u := by
  have hw : Continuous (factor P.dir x y J h u) := by
    unfold factor
    refine Continuous.rexp (Continuous.add (continuous_finsetSum _ fun e _ => ?_)
      (continuous_finsetSum _ fun i _ => ?_))
    · exact continuous_const.mul ((Word.edge (x e) (y e)).continuous P.cont)
    · exact continuous_const.mul ((Word.face i).continuous P.cont)
  simp only [average, add_mul, mul_assoc]
  rw [integral_add (f := fun a => r * (F a * factor P.dir x y J h u a))
      (g := fun a => t * (G a * factor P.dir x y J h u a))
      (((hF.mul hw).const_mul r).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (((hG.mul hw).const_mul t).integrable_of_hasCompactSupport
      (.of_compactSpace _)), integral_const_mul, integral_const_mul, add_div,
    mul_div_assoc, mul_div_assoc]

private theorem average_affine (hJ : 0 ≤ J) (hh : 0 ≤ h) (u : V → I) (r t : ℝ)
    {F : (V → P.Ω) → ℝ} (hF : Word P.dir F) :
    average P.μ P.dir x y J h (fun a => r + t * F a) u =
      r + t * average P.μ P.dir x y J h F u := by
  simpa only [mul_one, average_const P x y hJ hh] using
    average_linear P x y (J := J) (h := h) u r t (F := fun _ => 1) continuous_const
      (hF.continuous P.cont)

end

variable (S : Graph V E) (P Q : Sector) {H : (V → Coords) → ℝ} {r t : ℝ}

private theorem conditional_first (u : V → I) {F : (V → P.Ω) → ℝ}
    (hH : ∀ a b, H (sample P Q u a b) = F a) :
    S.conditional P Q H u = average P.μ P.dir S.x S.y S.J S.h F u := by
  simp only [conditional, hH, average_const Q S.x S.y S.hK S.hg]

theorem conditional_spin (x : V) (u : V → I) :
    S.conditional P Q (spin x) u =
      radius u x * average P.μ P.dir S.x S.y S.J S.h (face P.dir x) u := by
  rw [S.conditional_first P Q u (F := fun a => radius u x * face P.dir x a)
    (fun a b => spin_sample P Q u a b x), average_scale]

theorem conditional_left (u : V → I) {F : (V → P.Ω) → ℝ} (hF : Word P.dir F)
    (hH : ∀ a b, H (sample P Q u a b) = r + t * F a) :
    S.conditional P Q H u = r + t * average P.μ P.dir S.x S.y S.J S.h F u := by
  rw [S.conditional_first P Q u (F := fun a => r + t * F a) hH,
    average_affine P S.x S.y S.hJ S.hh u r t hF]

theorem conditional_left_mul (u : V → I) {F : (V → P.Ω) → ℝ} (hF : Word P.dir F)
    (hH : ∀ a b, H (sample P Q u a b) = r + t * F a) (ht : 0 ≤ t) (x : V) :
    S.conditional P Q H u * S.conditional P Q (spin x) u ≤
      S.conditional P Q (H * spin x) u := by
  have hf : Continuous (face P.dir x) := (Word.face x).continuous P.cont
  have hmul (a : V → P.Ω) (b : V → Q.Ω) :
      (H * spin x) (sample P Q u a b) = (r * radius u x) * face P.dir x a +
        (t * radius u x) * (F * face P.dir x) a := by
    rw [Pi.mul_apply, hH, spin_sample, Pi.mul_apply]
    ring
  rw [S.conditional_left P Q u hF hH, S.conditional_spin,
    S.conditional_first P Q u hmul, average_linear P S.x S.y u _ _ hf
      ((hF.continuous P.cont).mul hf)]
  have ha := (P.good S.x S.y S.hJ S.hh).assoc hF x u
  refine le_trans (le_of_eq ?_) (add_le_add_right
    (mul_le_mul_of_nonneg_left ha (mul_nonneg ht (radius_nonneg u x))) _)
  ring

theorem conditional_right (u : V → I) {F : (V → Q.Ω) → ℝ} (hF : Word Q.dir F)
    (hH : ∀ a b, H (sample P Q u a b) = r + t * F b) :
    S.conditional P Q H u =
      r + t * average Q.μ Q.dir S.x S.y S.K S.g F (otherBlock u) := by
  simp only [conditional, hH, average_const P S.x S.y S.hJ S.hh,
    average_affine Q S.x S.y S.hK S.hg (otherBlock u) r t hF]

theorem conditional_right_mul (u : V → I) {F : (V → Q.Ω) → ℝ} (hF : Word Q.dir F)
    (hH : ∀ a b, H (sample P Q u a b) = r + t * F b) (x : V) :
    S.conditional P Q H u * S.conditional P Q (spin x) u =
      S.conditional P Q (H * spin x) u := by
  have hinner (a : V → P.Ω) :
      average Q.μ Q.dir S.x S.y S.K S.g
        (fun b => (H * spin x) (sample P Q u a b)) (otherBlock u) =
      (r + t * average Q.μ Q.dir S.x S.y S.K S.g F (otherBlock u)) *
        (radius u x * face P.dir x a) := by
    simp only [Pi.mul_apply, hH, spin_sample, mul_comm _ (radius u x * face P.dir x a)]
    rw [average_scale, average_affine Q S.x S.y S.hK S.hg (otherBlock u) r t hF]
  rw [S.conditional_right P Q u hF hH, S.conditional_spin, conditional]
  simp only [hinner, average_scale]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Graph
