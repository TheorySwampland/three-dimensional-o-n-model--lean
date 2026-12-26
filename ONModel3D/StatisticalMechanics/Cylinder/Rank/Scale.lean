module

public import ONModel3D.StatisticalMechanics.Cylinder.Rank.Upper
public import ONModel3D.StatisticalMechanics.Cylinder.Definition
import Mathlib.Tactic

/-! Degree control yields a uniform bound on the rotation shift at inverse width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rank

open Finset
open scoped ComplexConjugate

variable {N d : ℕ+} {n : ℕ} {R : Action N d} {c : ℝ}

variable {D ρ : ℝ} {L : ℕ+}

theorem casimir_of_degreeLE (hR : IsType R) (hc : HasCasimir R c) (hD : DegreeLE R D) :
    c ≤ D * ((N.val:ℝ) + D) := by
  have h := (Degree.degreeLE_iff hR).mp hD
  have hn : 0 ≤ (Degree.least hR : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ (Degree.least hR : ℝ) * (N.val + (Degree.least hR : ℝ)) := by
      linarith [upper hR hc]
    _ ≤ _ := mul_le_mul h (by gcongr) (by positivity) (hn.trans h)

theorem casimir_scale (hR : IsType R) (hc : HasCasimir R c)
    (hD : DegreeLE R (D * Real.sqrt L.val)) (hd : 0 ≤ D) :
    c ≤ D * ((N.val:ℝ) + D) * L.val := by
  have hL : (1 : ℝ) ≤ L.val := by exact_mod_cast L.property
  have hs : 1 ≤ Real.sqrt L.val := Real.one_le_sqrt.mpr hL
  refine (casimir_of_degreeLE hR hc hD).trans ?_
  calc
    _ ≤ D * Real.sqrt L.val * (N.val * Real.sqrt L.val + D * Real.sqrt L.val) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_left (le_mul_of_one_le_right (Nat.cast_nonneg _) hs) _) (by positivity)
    _ = D * ((N.val:ℝ) + D) * (Real.sqrt L.val) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]

theorem shift_le (hR : IsType R) (hc : HasCasimir R c)
    (hD : DegreeLE R (D * Real.sqrt L.val)) (hd : 0 ≤ D) (hρ : 0 < ρ) :
    shift ρ c L ≤ D * ((N.val:ℝ) + D) / (2 * ρ) := by
  have hL : (0 : ℝ) < L.val := by exact_mod_cast L.property
  rw [shift, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ D * ((N.val:ℝ) + D) * L.val * (2 * ρ) := by
      exact mul_le_mul_of_nonneg_right (casimir_scale hR hc hD hd) (by positivity)
    _ = _ := by ring

theorem uniform_shift (N : ℕ+) (hρ : 0 < ρ) (hD : 0 < D) :
    ∃ A : ℝ, Uniformly N D (fun L _ _ c _ => shift ρ c L ≤ A) := by
  refine ⟨D * ((N.val:ℝ) + D) / (2 * ρ), Filter.Eventually.of_forall ?_⟩
  exact fun _ _ _ _ hR hd _ hc _ _ => shift_le hR hc hd hD.le hρ

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rank
end
