module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Pair
import Mathlib.Tactic

/-! Absorb the paired quadratic cost into the saving in the drift. The
entropy price has the common scale of the snapshot estimate because the
entire half interval has length b/2 and t√b is small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream Filter
open Leaf (Side)

section Price
variable {b K R A B t ε : ℝ} (w : Difference.Window b K R) (ht : 0 < t)
    (hy : t * Real.sqrt b < 1/4) (hB : 0 ≤ B)

private theorem combine {g e d f p x y a h u v δ : ℝ}
    (hg : 0 ≤ g) (he : 0 ≤ e) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hδ : 0 ≤ δ) (hi : 0 ≤ g + e + d + f)
    (hn : f ≤ h + x / 131072 + a) (hd : d + y / 16384 ≤ p)
    (hx : x ≤ 2*y + δ) (hp : p + h ≤ 300000*u + 2*v) :
    y ≤ (2:ℝ)^36 * (g + u + v + a + e + δ) := by
  linarith only [hg,he,ha,hu,hv,hδ,hi,hn,hd,hx,hp]

include w ht hy hB

theorem price_le (E : Type) [Fintype E] :
    b/2 * price E b B t + 1048576 * (B*t^2) ≤
      300000 * ((B + Fintype.card (Side E)) * t / Real.sqrt b) +
      2 * (Fintype.card (Side E) * Real.exp (-(1 / (2*Real.sqrt b)))) := by
  let d : ℝ := Fintype.card (Side E)
  let u := Real.exp (-(1 / (2*Real.sqrt b)))
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hu : 0 ≤ u := (Real.exp_pos _).le
  have hb := w.hb
  have h₁ : b ≤ 1 := by linarith only [w.hc]
  have h₂ : B*t^2 ≤ (B*t/Real.sqrt b)/4 := by
    rw [div_right_comm,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hy.le (mul_nonneg hB ht.le)]
  have h₃ : b/2 * price E b B t = 8*(3*B+64*d)*t/Real.sqrt b + 3/2*b*d*u := by
    unfold price d u
    field_simp
    ring
  rw [h₃]
  change _ ≤ 300000 * ((B+d)*t/Real.sqrt b) + 2*(d*u)
  rw [show 8*(3*B+64*d)*t/Real.sqrt b = 24*(B*t/Real.sqrt b) + 512*(d*t/Real.sqrt b) by ring,
    show (B+d)*t/Real.sqrt b = B*t/Real.sqrt b + d*t/Real.sqrt b by ring]
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (mul_nonneg hd hu),
    show 0 ≤ B*t/Real.sqrt b by positivity,show 0 ≤ d*t/Real.sqrt b by positivity,
    mul_nonneg hd hu]

end Price

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (a : E → ℝ) {b K R A B t ε : ℝ} (w : Difference.Window b K R)
    (ht : 0 < t) (hy : t * Real.sqrt b < 1/4) (hB : 0 ≤ B) (hA : 0 ≤ A) (hε : 0 < ε)

include w ht hy hB hA hε

theorem with_error :
    ∀ᶠ n : ℕ in atTop, ∀ (ν : Measure (World N V E (2*n))) [IsProbabilityMeasure ν],
      (∀ᵐ ω ∂ν, Flow.Bounded K ω.1) →
      (∀ᵐ ω ∂ν, ∀ i, Mesh.maximum ω.2 i ≤ R) →
      Shift.Entropy ν (G.law (2*n) (Ito.size b n)) (B*t^2) →
      Large G a b A ν →
      Ito.size b n * (∫ ω, total G a b ω ∂ν) ≤ (2:ℝ)^36 *
        ((∫ ω, G.gain a (b/2) (now ω n) ∂ν) +
          (B + Fintype.card (Side E)) * t / Real.sqrt b +
          Fintype.card (Side E) * Real.exp (-(1/(2*Real.sqrt b))) + b*A +
          (∫ ω, |Flow.error G a ω.1 b n ω.2| ∂ν) + ε) := by
  filter_upwards [eventually_gt_atTop 0,eventual_bill w G a hε] with n hn hc ν _ hq hx he hl
  have h : Support K R ν := ⟨hq,hx⟩
  have hb := w.hb
  have hi := (rate_sum w G a h hn he ht hy hB).1
  exact combine (integral_start_nonneg w G a h) (integral_nonneg fun _ => abs_nonneg _)
    (mul_nonneg hb.le hA)
    (by positivity) (by positivity) hε.le (by simpa only [add_sub_assoc] using initial_le w G a h hn hi)
    (noise_pair w G a h hn he hl) (rate_integral w G a h hn he ht hy hB)
    (hc ν h) (price_le w ht hy hB E)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end
