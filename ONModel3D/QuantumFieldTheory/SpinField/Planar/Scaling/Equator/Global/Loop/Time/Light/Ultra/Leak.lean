module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Local
import Mathlib.Tactic.NoncommRing

/-! # Locality from an energy band and heat tails -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow

open Filter Complex
open scoped InnerProductSpace ComplexConjugate

private theorem sandwich_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {F G P Z : H →L[ℂ] H} {A L Ct Cr e : ℝ}
    (hFstar : star F = F) (hPstar : star P = P)
    (hF : ‖F‖ ≤ 1) (hG : ‖G‖ ≤ 1) (hP : ‖P‖ ≤ 1) (hL : 0 ≤ L) (he : 0 ≤ e)
    (hband : ‖P * Z * P‖ ≤ A * e) (hZ : ‖Z‖ ≤ L * e)
    (ht : ‖(1 - P) * F‖ * L ≤ Ct) (hr : ‖(1 - P) * G‖ * L ≤ Cr) :
    ‖F * Z * G‖ ≤ (A + Ct + Cr) * e := by
  have htail : ‖F * (1 - P)‖ = ‖(1 - P) * F‖ := by
    rw [← norm_star (F * (1 - P)), star_mul, star_sub, star_one, hPstar, hFstar]
  have hmain : ‖F * (P * Z * P) * G‖ ≤ A * e := by
    simpa only [one_mul, mul_one] using norm_mul_le_of_le (norm_mul_le_of_le hF hband) hG
  have hPG : ‖P * G‖ ≤ 1 := by
    simpa only [one_mul] using norm_mul_le_of_le hP hG
  have hleft : ‖F * (1 - P) * Z * (P * G)‖ ≤ Ct * e := by
    calc
      _ ≤ ‖F * (1 - P)‖ * (L * e) * 1 :=
        norm_mul_le_of_le (norm_mul_le_of_le le_rfl hZ) hPG
      _ ≤ _ := by
        rw [mul_one, htail, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ht he
  have hright : ‖F * Z * ((1 - P) * G)‖ ≤ Cr * e := by
    calc
      _ ≤ ‖F‖ * (L * e * ‖(1 - P) * G‖) := by
        rw [mul_assoc]
        exact norm_mul_le_of_le le_rfl (norm_mul_le_of_le hZ le_rfl)
      _ ≤ 1 * (L * e * ‖(1 - P) * G‖) :=
        mul_le_mul_of_nonneg_right hF (mul_nonneg (mul_nonneg hL he) (norm_nonneg _))
      _ = ‖(1 - P) * G‖ * L * e := by rw [one_mul]; ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hr he
  rw [show F * Z * G = F * (P * Z * P) * G + F * (1 - P) * Z * (P * G) +
    F * Z * ((1 - P) * G) by noncomm_ring]
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
  simpa only [add_mul] using add_le_add (add_le_add hmain hleft) hright

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  (D : Flow E) (U : Ultrafilter ι)

def bracket (X Y : operators E) (i : ι) (s : ℝ) : E i →L[ℂ] E i :=
  X.val i * (D.T i s * Y.val i * D.T i (-(s : ℂ))) -
    (D.T i s * Y.val i * D.T i (-(s : ℂ))) * X.val i

theorem local_of_band {X Y : operators E} (P : ∀ i, E i →L[ℂ] E i) (L : ι → ℝ)
    {d A : ℝ} (hd : 0 < d) (ha : 0 ≤ A) (hl : ∀ i, 0 ≤ L i)
    (hp : ∀ i, star (P i) = P i) (hn : ∀ i, ‖P i‖ ≤ 1)
    (hb : ∀ᶠ i in U, ∀ s : ℝ, |s| ≤ d → ‖P i * D.bracket X Y i s * P i‖ ≤ A * |s|)
    (hg : ∀ᶠ i in U, ∀ s : ℝ, |s| ≤ d → ‖D.bracket X Y i s‖ ≤ L i * |s|)
    (htail : ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in U, ‖(1 - P i) * D.T i (t * I)‖ * L i ≤ C) : D.Local U X Y := by
  intro t ht x r hr y
  obtain ⟨Ct, hCt, ht'⟩ := htail t ht
  obtain ⟨Cr, hCr, hr'⟩ := htail r hr
  obtain ⟨Bx, hx⟩ := x.property
  obtain ⟨By, hy⟩ := y.property
  have htim : 0 ≤ ((t : ℂ) * I).im := by simpa using ht.le
  have hrim : 0 ≤ ((r : ℂ) * I).im := by simpa using hr.le
  refine ⟨d, |Bx| * (|By| * (A + Ct + Cr)), hd, by positivity, ?_⟩
  filter_upwards [hb, hg, ht', hr'] with i hbi hgi hti hri
  intro s hs
  let F := D.T i (t * I)
  let G := D.T i (r * I)
  let Z := D.bracket X Y i s
  have hFstar : star F = F := by
    dsimp only [F]
    rw [D.adjoint]
    simp
  have hnorm : ‖F * Z * G‖ ≤ (A + Ct + Cr) * |s| :=
    sandwich_bound hFstar (hp i) (D.bound i _ htim) (D.bound i _ hrim) (hn i)
      (hl i) (abs_nonneg _) (hbi s hs) (hgi s hs) hti hri
  change ‖⟪(D.heat t x).val i, Z ((D.heat r y).val i)⟫_ℂ‖ ≤ _
  simp only [heat, act_apply, D.time_apply htim, D.time_apply hrim]
  change ‖⟪F (x.val i), Z (G (y.val i))⟫_ℂ‖ ≤ _
  rw [← hFstar, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  change ‖⟪x.val i, (F * Z * G) (y.val i)⟫_ℂ‖ ≤ _
  have hvec : ‖(F * Z * G) (y.val i)‖ ≤ ((A + Ct + Cr) * |s|) * |By| :=
    ((F * Z * G).le_opNorm _).trans
      (mul_le_mul hnorm ((hy i).trans (le_abs_self _)) (norm_nonneg _)
        ((norm_nonneg _).trans hnorm))
  calc
    _ ≤ |Bx| * (((A + Ct + Cr) * |s|) * |By|) :=
      (norm_inner_le_norm _ _).trans
        (mul_le_mul ((hx i).trans (le_abs_self _)) hvec (norm_nonneg _) (abs_nonneg _))
    _ = _ := by ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow
end
