module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Boundary
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence

/-! Changing one coordinate of a sign weight affects only the six incident
bonds, os/vector/patch.md, lines 43–45. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Amplitude
open Replacement (signAt abs_signAt)
open scoped unitInterval

variable {D : Finset Site}

theorem abs_log_w_sub (β : ℝ) {i : Site} {z y : Site → ℝ}
    (hd : ∀ x, x ≠ i → z x = y x) (hz : ∀ x, |z x| ≤ 1) (hy : ∀ x, |y x| ≤ 1)
    (b : Sign.Assignment D) :
    |Real.log (w β z b) - Real.log (w β y b)| ≤ (6 * |β|) * |z i - y i| := by
  let S := incidentBonds D ∩ incidentBonds {i}
  let Δ := fun e : Site × Fin 3 =>
    value z b e.1 * value z b (target e) - value y b e.1 * value y b (target e)
  have hfix (x : Site) (hx : x ≠ i) : value z b x = value y b x :=
    congrArg (· * signAt b x) (hd x hx)
  have hdiff : |value z b i - value y b i| = |z i - y i| := by
    rw [value, value, ← sub_mul, abs_mul, abs_signAt, mul_one]
  have hs : ∑ e ∈ S, Δ e = ∑ e ∈ incidentBonds D, Δ e := by
    apply Finset.sum_subset (show S ⊆ incidentBonds D from Finset.inter_subset_left)
    intro e he hn
    have h : e ∉ incidentBonds {i} := fun h => hn (Finset.mem_inter.mpr ⟨he,h⟩)
    simp only [mem_incident, Finset.mem_singleton, not_or] at h
    unfold Δ
    rw [hfix _ h.1, hfix _ h.2, sub_self]
  have hb (e : Site × Fin 3) (he : e ∈ S) : |Δ e| ≤ |z i - y i| := by
    have hne : target e ≠ e.1 := by
      intro h
      have heq := congrFun h e.2
      simp [target] at heq
    have h := (Finset.mem_inter.mp he).2
    simp only [mem_incident, Finset.mem_singleton] at h
    unfold Δ
    rcases h with h | h
    · rw [h, hfix _ (hne.trans_eq h), ← sub_mul, abs_mul, hdiff]
      apply mul_le_of_le_one_right (abs_nonneg _)
      rw [value, abs_mul, abs_signAt, mul_one]
      exact hy _
    · rw [h, ← hfix _ (hne.symm.trans_eq h), ← mul_sub, abs_mul, hdiff]
      apply mul_le_of_le_one_left (abs_nonneg _)
      rw [value, abs_mul, abs_signAt, mul_one]
      exact hz _
  have hcard : (S.card : ℝ) ≤ 6 := by
    exact_mod_cast (Finset.card_le_card
      (show S ⊆ incidentBonds {i} from Finset.inter_subset_right)).trans
      (incident_singleton_card i)
  rw [w, w, Real.log_exp, Real.log_exp, ← mul_sub, abs_mul, mul_comm 6, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [energy, energy, ← Finset.sum_sub_distrib]
  change |∑ e ∈ incidentBonds D, Δ e| ≤ _
  rw [← hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hb).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (abs_nonneg _)

theorem abs_log_w_profile_sub (β : ℝ) {ρ c : Site → ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : ∀ x, ρ x ≤ 1) (hc : ∀ x, |c x| ≤ 1) {u v : ↥D → I}
    (i : ↥D) (h : ∀ j, j ≠ i → u j = v j) (b : Sign.Assignment D) :
    |Real.log (w β (profile ρ c u) b) - Real.log (w β (profile ρ c v) b)| ≤
      (6 * |β|) * |Real.sqrt (u i).val - Real.sqrt (v i).val| := by
  have hd : ∀ x, x ≠ i.val → profile ρ c u x = profile ρ c v x := by
    intro x hx
    by_cases hx' : x ∈ D
    · rw [profile_in _ _ _ hx', profile_in _ _ _ hx', AxialComparison.radius,
          AxialComparison.radius, h ⟨x,hx'⟩ (fun e => hx (congrArg Subtype.val e))]
    · rw [profile_out _ _ _ hx', profile_out _ _ _ hx']
  refine (abs_log_w_sub β hd (abs_profile_le hρ hρ1 hc u) (abs_profile_le hρ hρ1 hc v) b).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [profile_in _ _ _ i.property, profile_in _ _ _ i.property, ← mul_sub, abs_mul,
    abs_of_nonneg (hρ _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hρ1 _)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
