module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Abel

/-! A second-order Taylor remainder with two moving arguments.
The mixed bound keeps both factors of the source size when the
base point changes. All estimates hold in arbitrary real normed spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning

open Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The half-radius leaves room for the background as well as a source. -/
structure Regular (T : E → F) (D : E → E →L[ℝ] F) (r C : ℝ) : Prop where
  radius : 0 ≤ r
  nonneg : 0 ≤ C
  first : ∀ x, ‖x‖ ≤ r+r → HasFDerivAt T (D x) x
  second : ∃ A : E → E →L[ℝ] E →L[ℝ] F,
    (∀ x, ‖x‖ ≤ r+r → HasFDerivAt D (A x) x ∧ ‖A x‖ ≤ C) ∧
    ∀ x, ‖x‖ ≤ r+r → ∀ y, ‖y‖ ≤ r+r → ‖A x - A y‖ ≤ C * ‖x-y‖

def remainder (T : E → F) (D : E → E →L[ℝ] F) (B Y : E) : F :=
  T (B + Y) - T B - D B Y

variable {T : E → F} {D : E → E →L[ℝ] F} {r C : ℝ} {B Y Z : E}

private theorem mean {f : E → F} {g : E → E →L[ℝ] F}
    (hf : ∀ x, ‖x‖ ≤ r → HasFDerivAt f (g x) x)
    (hg : ∀ x, ‖x‖ ≤ r → ‖g x‖ ≤ C) (hy : ‖Y‖ ≤ r) (hz : ‖Z‖ ≤ r) :
    ‖f Y - f Z‖ ≤ C * ‖Y-Z‖ := by
  have h (x : E) : x ∈ closedBall (0 : E) r ↔ ‖x‖ ≤ r := by simp
  exact (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => (hf x ((h x).mp hx)).hasFDerivWithinAt)
    (fun x hx => hg x ((h x).mp hx)) ((h Z).mpr hz) ((h Y).mpr hy)

private theorem mean_apply {f : E → F} {g : E → E →L[ℝ] F} (hc : 0 ≤ C)
    (hg : ∀ x, ‖x‖ ≤ r → HasFDerivAt f (g x) x ∧ ∀ u, ‖g x u‖ ≤ C * ‖u‖)
    (hy : ‖Y‖ ≤ r) (hz : ‖Z‖ ≤ r) : ‖f Y - f Z‖ ≤ C * ‖Y-Z‖ :=
  mean (fun x h => (hg x h).1) (fun x h => (g x).opNorm_le_bound hc (hg x h).2) hy hz

/-- A uniform third derivative bound gives the required moving-base
estimate, with no compactness hypothesis on the ball. -/
theorem of_third (hr : 0 ≤ r) (hc : 0 ≤ C)
    (hD : ∀ x, ‖x‖ ≤ r+r → HasFDerivAt T (D x) x)
    (A : E → E →L[ℝ] E →L[ℝ] F) (G : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] F)
    (hA : ∀ x, ‖x‖ ≤ r+r → HasFDerivAt D (A x) x ∧ ‖A x‖ ≤ C)
    (hG : ∀ x, ‖x‖ ≤ r+r → HasFDerivAt A (G x) x ∧ ∀ u, ‖G x u‖ ≤ C * ‖u‖) :
    Regular T D r C :=
  ⟨hr, hc, hD, A, hA, fun _ hx _ hy => mean_apply (f := A) (g := G) hc hG hx hy⟩

private theorem translate {f : E → F} {g : E →L[ℝ] F}
    (h : HasFDerivAt f g (B+Y)) : HasFDerivAt (fun x => f (B+x)) g Y :=
  h.comp Y ((hasFDerivAt_id (𝕜 := ℝ) Y).const_add B)

namespace Regular

variable (h : Regular T D r C)
include h

theorem derivative (hy : ‖Y‖ ≤ r+r) (hz : ‖Z‖ ≤ r+r) :
    ‖D Y - D Z‖ ≤ C * ‖Y-Z‖ := by
  obtain ⟨A, hA, _⟩ := h.second
  exact mean (fun x hx => (hA x hx).1) (fun x hx => (hA x hx).2) hy hz

theorem mixed (hb : ‖B‖ ≤ r) (hy : ‖Y‖ ≤ r) :
    ‖D (B+Y) - D B - (D Y - D 0)‖ ≤ C * ‖B‖ * ‖Y‖ := by
  obtain ⟨A, hA, hL⟩ := h.second
  have he (x : E) (hx : ‖x‖ ≤ r) : ‖B+x‖ ≤ r+r := (norm_add_le _ _).trans (add_le_add hb hx)
  have hx' (x : E) (hx : ‖x‖ ≤ r) : ‖x‖ ≤ r+r := hx.trans (le_add_of_nonneg_right h.radius)
  have h1 (x : E) (hx : ‖x‖ ≤ r) :
      HasFDerivAt (fun z => D (B+z) - D z) (A (B+x) - A x) x :=
    (translate (hA _ (he x hx)).1).sub (hA x (hx' x hx)).1
  have h2 (x : E) (hx : ‖x‖ ≤ r) : ‖A (B+x) - A x‖ ≤ C * ‖B‖ := by
    simpa only [add_sub_cancel_right] using hL _ (he x hx) x (hx' x hx)
  have hm := mean h1 h2 hy (Z := 0) (by simpa using h.radius)
  rw [add_zero, sub_zero] at hm
  convert hm using 2
  abel

private theorem diff (hb : ‖B‖ ≤ r) (hy : ‖Y‖ ≤ r) :
    HasFDerivAt (remainder T D B) (D (B+Y) - D B) Y :=
  ((translate (h.first _ ((norm_add_le _ _).trans (add_le_add hb hy)))).sub_const
    (T B)).sub (D B).hasFDerivAt

theorem background (hb : ‖B‖ ≤ r) (hy : ‖Y‖ ≤ r) :
    ‖remainder T D B Y - remainder T D 0 Y‖ ≤ C * ‖B‖ * ‖Y‖ ^ 2 := by
  have h1 (x : E) (hx : ‖x‖ ≤ ‖Y‖) :
      HasFDerivAt (fun z => remainder T D B z - remainder T D 0 z)
        (D (B+x) - D B - (D x - D 0)) x := by
    have hm := (h.diff hb (hx.trans hy)).sub
      (h.diff (B := 0) (by simpa using h.radius) (hx.trans hy))
    rwa [zero_add] at hm
  have h2 (x : E) (hx : ‖x‖ ≤ ‖Y‖) :
      ‖D (B+x) - D B - (D x - D 0)‖ ≤ C * ‖B‖ * ‖Y‖ :=
    (h.mixed hb (hx.trans hy)).trans (mul_le_mul_of_nonneg_left hx
      (mul_nonneg h.nonneg (norm_nonneg _)))
  have hm := mean h1 h2 (Y := Y) le_rfl (Z := 0) (by simp)
  simpa [remainder, sq, mul_assoc] using hm

theorem source (hb : ‖B‖ ≤ r) {s : ℝ} (hs : s ≤ r) (hy : ‖Y‖ ≤ s) (hz : ‖Z‖ ≤ s) :
    ‖remainder T D B Z - remainder T D B Y‖ ≤ C * s * ‖Z-Y‖ := by
  refine mean (fun x hx => h.diff hb (hx.trans hs)) ?_ hz hy
  intro x hx
  have hm := h.derivative ((norm_add_le B x).trans (add_le_add hb (hx.trans hs)))
    (hb.trans (le_add_of_nonneg_right h.radius))
  rw [add_sub_cancel_left] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hx h.nonneg)

end Regular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning
