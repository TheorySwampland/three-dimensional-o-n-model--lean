module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Direction
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Magnet
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Prediction
import Mathlib.Tactic.Positivity

/-! The two positive-boundary magnetizations in os/vector/patch.md,
lines 43–49. Their coordinate errors add before applying the balance
identity, giving a single bound for both colors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open AxialComparison (otherBlock continuous_otherBlock)
open Amplitude (profile profile_in profile_out profile_nonneg abs_profile_le
  continuous_profile_param read)
open scoped unitInterval

variable {D Λ : Finset Site} {ρ : Site → ℝ} {β : ℝ}

def cost (β : ℝ) (D : Finset Site) (ρ : Site → ℝ) (x : Site) (t : ↥D → I) : ℝ :=
  plus β D (profile ρ 0 t) x + plus β D (profile ρ 0 (otherBlock t)) x

theorem continuous_cost (β : ℝ) (D : Finset Site) (x : Site) :
    Continuous (fun p : (Site → ℝ) × (↥D → I) => cost β D p.1 x p.2) :=
  ((continuous_plus β D x).comp
    (continuous_profile_param continuous_fst continuous_const continuous_snd)).add
    ((continuous_plus β D x).comp (continuous_profile_param continuous_fst continuous_const
      (continuous_otherBlock.comp continuous_snd)))

theorem cost_nonneg (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (D : Finset Site) (x : Site) (t : ↥D → I) :
    0 ≤ cost β D ρ x t :=
  add_nonneg (plus_nonneg hβ (fun i _ => profile_nonneg hρ le_rfl t i) x)
    (plus_nonneg hβ (fun i _ => profile_nonneg hρ le_rfl (otherBlock t) i) x)

theorem cost_le (β : ℝ) (D : Finset Site) (ρ : Site → ℝ) (x : Site) (t : ↥D → I) :
    cost β D ρ x t ≤ 2 := by
  rw [cost, ← one_add_one_eq_two]
  exact add_le_add (abs_le.mp (abs_plus _ _ _ _)).2 (abs_le.mp (abs_plus _ _ _ _)).2

theorem abs_cost_sub (β : ℝ) (hρ : 0 ≤ ρ) (hb : ∀ x, ρ x ≤ 1)
    (x : Site) (i : ↥D) (t v : ↥D → I) (he : ∀ j, j ≠ i → t j = v j) :
    |cost β D ρ x t - cost β D ρ x v| ≤ 24 * |β| * |balance (t i) - balance (v i)| := by
  have hu (u : ↥D → I) : ∀ j, |profile ρ 0 u j| ≤ 1 :=
    abs_profile_le hρ hb (fun _ => by simp) u
  have hd {s w : ↥D → I} (hs : ∀ j, j ≠ i → s j = w j) (y : Site) (hy : y ≠ i.val) :
      profile ρ 0 s y = profile ρ 0 w y := by
    by_cases h : y ∈ D
    · rw [profile_in _ _ _ h, profile_in _ _ _ h, AxialComparison.radius,
        AxialComparison.radius, hs ⟨y,h⟩ (fun h' => hy (congrArg Subtype.val h'))]
    · rw [profile_out _ _ _ h, profile_out _ _ _ h]
  have ho (j : ↥D) (hj : j ≠ i) : otherBlock t j = otherBlock v j :=
    congrArg unitInterval.symm (he j hj)
  rw [cost, cost, add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add
    (abs_plus_sub β i (hd he) (hu t) (hu v) D x)
    (abs_plus_sub β i (hd ho) (hu _) (hu _) D x)).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_profile_sub hρ hb 0 0 t v i) (by positivity)

theorem cost_eq (h : D ⊆ Λ) (β : ℝ) (ρ c d : Site → ℝ) (x : Site) (t : ↥Λ → I) :
    cost β D ρ x (read h t) =
      plus β D (profile ρ c t) x + plus β D (profile ρ d (otherBlock t)) x := by
  have he (u : ↥Λ → I) (g : Site → ℝ) (y : Site) (hy : y ∈ D) :
      profile ρ 0 (read h u) y = profile ρ g u y := by
    rw [profile_in _ _ _ hy, profile_in _ _ _ (h hy)]
    rfl
  exact congrArg₂ (· + ·) (plus_congr β (he t c) x)
    (plus_congr β (he (otherBlock t) d) x)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
end
