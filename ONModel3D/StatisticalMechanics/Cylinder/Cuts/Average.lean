module

public import ONModel3D.StatisticalMechanics.Cylinder.Cuts.Jump
import Mathlib.Tactic

/-! The total mean jump over thresholds and sites follows from the
Laplace shift estimate, with a dimension-free constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cuts

open MeasureTheory High Displacement
open Stiffness.Cut.Random

variable {L b d : ℕ+} {r a z X : ℝ}
  {A B : Finset (Torus L b d)} {i j : Torus L b d}
  {ξ : Torus L b d → ℝ} {W : Finset (Torus L b d) → ℝ}

def variation (A : Finset (Torus L b d)) (W : Finset (Torus L b d) → ℝ) (r z : ℝ) :=
  ∑ j, ∫ ξ, jump A W r z ξ j ∂noise (fun _ => r)

theorem variation_nonneg (A : Finset (Torus L b d)) (hW : Monotone W) (hr : 0 ≤ r) (z : ℝ) :
    0 ≤ variation A W r z :=
  Finset.sum_nonneg fun j _ => integral_nonneg fun _ => jump_nonneg hW hr j

theorem integrable_jump (A : Finset (Torus L b d))
    (hX : ∀ S, 0 ≤ W S ∧ W S ≤ X) (hr : 0 < r) (z : ℝ) (j : Torus L b d) :
    Integrable (fun ξ => jump A W r z ξ j) (noise (fun _ => r)) := by
  let f (ξ : Torus L b d → ℝ) := W (cut A z ξ)
  have hm : Measurable f :=
    (measurable_cut A W).comp ((measurable_const (a := z)).prodMk measurable_id)
  have hb (ξ) : |f ξ| ≤ X := (abs_of_nonneg (hX _).1).trans_le (hX _).2
  have hi := integrable_shift (s := fun _ => r) (fun _ => hr) hm hb
  simpa only [jump, f, ← sub_eq_add_neg] using
    (hi (Pi.single j (8 * r))).sub' (hi (-Pi.single j (8 * r)))

theorem variation_bound (A : Finset (Torus L b d)) (hW : Monotone W)
    (hX : ∀ S, 0 ≤ W S ∧ W S ≤ X) (hr : 0 < r) {z₀ z₁ : ℝ} (hz : z₀ ≤ z₁) :
    IntegrableOn (variation A W r) (Set.Ioc z₀ z₁) ∧
    (∫ z in Set.Ioc z₀ z₁, variation A W r z) ≤ 16 * r * Real.exp 24 * X := by
  let Φ (z : ℝ) (ξ : Torus L b d → ℝ) := W (cut A z ξ)
  have hb (z ξ) : |Φ z ξ| ≤ X := (abs_of_nonneg (hX _).1).trans_le (hX _).2
  let f (j : Torus L b d) (z : ℝ) := ∫ ξ, jump A W r z ξ j ∂noise (fun _ => r)
  have hi (j : Torus L b d) : IntegrableOn (f j) (Set.Ioc z₀ z₁) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hz]
    simpa only [f, jump, Φ, ← sub_eq_add_neg] using
      intervalIntegrable_increment (s := fun _ => r) (Φ := Φ) (fun _ => hr)
        (measurable_cut A W) hb (Pi.single j (8*r)) (-Pi.single j (8*r)) z₀ z₁
  refine ⟨integrable_finsetSum _ fun j _ => hi j, ?_⟩
  change (∫ z in Set.Ioc z₀ z₁, ∑ j, f j z) ≤ _
  rw [integral_finsetSum _ fun j _ => hi j]
  have h := sum_shift_two_le (Φ := Φ) (s := fun _ => r) (σ := r) (A := Finset.univ)
    (m := 0) (ω := X) (h := 8*r) (fun _ => hr) (fun _ _ => rfl) (measurable_cut A W)
    (fun _ _ _ hle => hW (cut_mono hle)) (fun _ _ => (hX _).1)
    (fun _ _ => by rw [zero_add]; exact (hX _).2)
    (fun _ t _ _ => hW (cut_raise t)) hz (by positivity)
  simp only [intervalIntegral.integral_of_le hz] at h
  refine le_trans h (le_of_eq ?_)
  rw [show 3 * (8*r) / r = 24 by field_simp; ring]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cuts
end
