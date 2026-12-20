module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Conditional

/-! Restrict a finite sign law to an inner region and compare it with
the free or positive exterior law, os/vector/patch.md, lines 41–49. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Sign (Assignment)
open Amplitude (prob prob_pos sum_prob value read)
open Replacement (signAt abs_signAt signAt_mono)

variable {D Λ T : Finset Site} {β : ℝ} {z y : Site → ℝ}

theorem mean_congr (β : ℝ) (he : ∀ t ∈ neighborhood D, z t = y t)
    (F : Assignment D → ℝ) : mean β D z F = mean β D y F := by
  have hw (b : Assignment D) : Amplitude.w β z b = Amplitude.w β y b := by
    have hv : ∀ t ∈ neighborhood D, value z b t = value y b t :=
      fun t ht => congrArg (· * signAt b t) (he t ht)
    rw [Amplitude.w, Amplitude.w, Amplitude.energy_congr hv]
  simp only [mean, prob, Amplitude.mass, hw]

theorem abs_mean_sub_le {F : Assignment D → ℝ} {m C : ℝ}
    (h : ∀ b, |F b - m| ≤ C) : |mean β D z F - m| ≤ C := by
  have he : mean β D z F - m = ∑ b, (F b - m) * prob β z b := by
    simp only [mean, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_prob, mul_one]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun b : Assignment D => C * prob β z b) fun b _ => ?_).trans_eq
    (by rw [← Finset.mul_sum, sum_prob, mul_one])
  rw [abs_mul, abs_of_pos (prob_pos _ _ _)]
  exact mul_le_mul_of_nonneg_right (h b) (prob_pos _ _ _).le

theorem restrict_free (h : D ⊆ Λ) (hβ : 0 ≤ β) (hi : ∀ x ∈ Λ, 0 ≤ z x)
    (hb : ∀ x, |z x| ≤ 1) (hT : T ⊆ D) (F : Assignment D → ℝ)
    (hF : ∀ i : ↥D, ∀ b c : Assignment D, (∀ j, j ≠ i → b j = c j) →
      |F b - F c| ≤ if i.val ∈ T then (2:ℝ) else 0) :
    |mean β Λ z (fun b => F (read h b)) - mean β D (withExterior D z 0) F| ≤
      2 * ∑ x ∈ T, plus β D z x := by
  rw [mean_restrict]
  refine abs_mean_sub_le fun b => ?_
  have hfr (c : ℝ) : withExterior D (freeze D z b) c = withExterior D z c := by
    funext x
    by_cases hx : x ∈ D <;> simp [withExterior, freeze, hx]
  have hpos (x : Site) (hx : x ∈ D) : 0 ≤ freeze D z b x := by
    rw [freeze, ite_eq_left hx]
    exact hi x (h hx)
  have hout (x : Site) (hx : x ∉ D) : |freeze D z b x| ≤ 1 := by
    rw [freeze, ite_eq_right hx, value, abs_mul, abs_signAt, mul_one]
    exact hb x
  simpa only [plus, hfr] using sign_free hβ hT hpos hout F hF

private theorem plus_le_mean (h : D ⊆ Λ) (hβ : 0 ≤ β) (hi : ∀ t ∈ Λ, 0 ≤ z t)
    (hi' : ∀ t ∈ D, z t = y t) (ho : ∀ t ∉ D, withExterior Λ z 1 t ≤ y t)
    {x : Site} (hx : x ∈ D) :
    plus β Λ z x ≤ mean β D y (fun a => signAt a x) := by
  let Z := withExterior Λ z 1
  let F := fun a : Assignment D => signAt a x
  have he : plus β Λ z x = mean β Λ Z (fun b => F (read h b)) := by
    simp only [plus, mean, Z, F, signAt, dite_eq_left hx, dite_eq_left (h hx), Amplitude.read]
  rw [he, mean_restrict, mean]
  refine (Finset.sum_le_sum (g := fun b : Assignment Λ => mean β D y F * prob β Z b)
    fun b _ => ?_).trans_eq (by rw [← Finset.mul_sum, sum_prob, mul_one])
  apply mul_le_mul_of_nonneg_right _ (prob_pos _ _ _).le
  have hin (t : Site) (ht : t ∈ D) : 0 ≤ freeze D Z b t ∧ freeze D Z b t = y t := by
    rw [freeze, ite_eq_left ht, show Z t = z t by simp [Z,withExterior,h ht]]
    exact ⟨hi t (h ht), hi' t ht⟩
  have hout (t : Site) (ht : t ∉ D) : freeze D Z b t ≤ y t := by
    have hn : 0 ≤ Z t := by
      by_cases hu : t ∈ Λ
      · simpa [Z,withExterior,hu] using hi t hu
      · simp [Z,withExterior,hu]
    rw [freeze, ite_eq_right ht, value]
    exact (mul_le_of_le_one_right hn (le_abs_self _ |>.trans (abs_signAt b t).le)).trans (ho t ht)
  exact prob_order hβ hin hout F (signAt_mono x)

theorem plus_mono (h : D ⊆ Λ) (hβ : 0 ≤ β) (hi : ∀ t ∈ Λ, 0 ≤ z t)
    (hb : ∀ t, |z t| ≤ 1) {x : Site} (hx : x ∈ D) :
    plus β Λ z x ≤ plus β D z x := by
  refine plus_le_mean (y := withExterior D z 1) h hβ hi
    (fun t ht => by simp [withExterior,ht]) (fun t ht => ?_) hx
  by_cases hu : t ∈ Λ
  · simpa [withExterior,ht,hu] using (le_abs_self (z t)).trans (hb t)
  · simp [withExterior,ht,hu]

theorem full_le_actual (h : neighborhood D ⊆ Λ) (hβ : 0 ≤ β) (hi : ∀ t ∈ Λ, 0 ≤ z t)
    (_hb : ∀ t, |z t| ≤ 1) {x : Site} (hx : x ∈ D) :
    plus β Λ z x ≤ mean β D z (fun a => signAt a x) := by
  have he (t : Site) (ht : t ∈ neighborhood D) : withExterior Λ z 1 t = z t := by
    simp [withExterior,h ht]
  rw [← mean_congr β he]
  exact plus_le_mean ((subset_neighborhood D).trans h) hβ hi
    (fun t ht => (he t (subset_neighborhood D ht)).symm) (fun _ _ => le_rfl) hx

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
