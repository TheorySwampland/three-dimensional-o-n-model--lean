module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Reading
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Layer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! In a region with positive exterior signs the two-point function of a bond which
touches the region is at least the one of the bond alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Directional (adjacent)
open Local (pairs exterior extend)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {β : ℝ} {a : Site → ℝ} {Λ : Finset Site} {x y : Site}

/-- A mean is at least the mean in its own field alone. -/
theorem tanh_le_mean {V : Type} [Fintype V] {K : V → V → ℝ} {h : V → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (hh : ∀ i, 0 ≤ h i) {i : V} {t : ℝ} (ht : 0 ≤ t) (hi : t ≤ h i) : Real.tanh t ≤ mean K h i := by
  let h' := h - fieldAt i t
  have h0 (j : V) : 0 ≤ h' j := by
    by_cases hj : j = i
    · subst hj
      simpa [h'] using hi
    · simpa [h', hj] using hh j
  have e : h = h' + fieldAt i t := (sub_add_cancel h (fieldAt i t)).symm
  have h1 := mean_nonneg K hK h' h0 i
  have h2 : 0 ≤ Real.tanh t := Frozen.tanh_nonneg ht
  rw [e, mean_field_update, le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos (mul_nonneg h1 h2))]
  have h3 := mul_nonneg h1 (sub_nonneg.mpr (Real.tanh_sq_lt_one t).le)
  linarith only [h3]

/-- The two-point function of a bond which touches the region. -/
theorem tanh_le_plusBox (hβ : 0 ≤ β) (ha : ∀ z, 0 ≤ a z) (h : y ∈ adjacent x) (hx : x ∈ Λ) :
    Real.tanh (β * (a x * a y)) ≤ Color.plusBox β 0 a Λ fun ω => sign (ω x) * sign (ω y) := by
  by_cases hy : y ∈ Λ
  · rw [Color.plusBox_pair hx hy]
    have hne : (⟨x, hx⟩ : ↥Λ) ≠ ⟨y, hy⟩ := fun he => by
      have h1 : x = y := congrArg Subtype.val he
      exact Directional.not_adjacent x (by rwa [← h1] at h)
    have h1 := Color.tanh_le_pair (Color.inner_symm β Λ) (Color.inner_nonneg hβ)
      (Color.outer_nonneg (a := a) hβ le_rfl ha) (a := Color.within Λ a) (fun i => ha i) hne
    have hc : Color.inner β Λ ⟨x, hx⟩ ⟨y, hy⟩ = β := ite_eq_left h
    rwa [hc] at h1
  · have hJ := Frozen.bond_nonneg hβ ha
    have hg := Frozen.site_nonneg (η := 0) le_rfl ha
    rw [Color.plusBox, Local.plus_eq_average]
    have e : (fun b : ↥Λ → Bool => sign (extend b x) * sign (extend b y)) =
        fun b => sgn (b ⟨x, hx⟩) := funext fun b => by
      rw [Local.extend_in b ⟨x, hx⟩, Local.extend_out b hy]
      exact mul_one _
    rw [e]
    refine tanh_le_mean (Local.pairs_nonneg hJ) (Local.exterior_nonneg hJ hg)
      (mul_nonneg hβ (mul_nonneg (ha x) (ha y))) ?_
    obtain ⟨f, hf⟩ := Directional.mem_adjacent_iff.mp h
    have hfi : f ∈ incidentBonds Λ := mem_incident.mpr (by
      rcases hf with ⟨h1, _⟩ | ⟨_, h1⟩
      · exact .inl (h1 ▸ hx)
      · exact .inr (h1 ▸ hx))
    have h1 := Finset.single_le_sum (f := fun e : LatticeBond =>
      ((if e.1 = x ∧ target e ∉ Λ then Frozen.bond β a e else 0) +
        if target e = x ∧ e.1 ∉ Λ then Frozen.bond β a e else 0)) (fun e _ => add_nonneg
          (ite_nonneg (hJ e) le_rfl) (ite_nonneg (hJ e) le_rfl)) hfi
    refine le_trans (le_trans ?_ h1) (le_add_of_nonneg_left (hg x))
    rcases hf with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · simp only [h2, h3, hy, not_false_eq_true, and_self, ite_true]
      refine le_add_of_le_of_nonneg (le_of_eq ?_) (ite_nonneg (hJ f) le_rfl)
      rw [Frozen.bond, h2, h3]
    · simp only [h2, h3, hy, not_false_eq_true, and_self, ite_true]
      refine le_add_of_nonneg_of_le (ite_nonneg (hJ f) le_rfl) (le_of_eq ?_)
      rw [Frozen.bond, h2, h3, mul_comm (a x)]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
