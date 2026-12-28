module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair.Turn
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The detector's finite orbit selects the required magnetic
difference. The scalar and odd terms are canceled algebraically. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open QFTInfra.CFT
open Scaling.Collision (HasProducts)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {n m : ℕ}

open Multiple.Expansion.Window (Block)
open Shear.Positive (Magnetic Points Proper)
open Insertion.Radial (state inv_ne inv_radius inv_injective)
open Stress.Geometry

variable {x : Point 2} {r : Spacing} {f g : RealTest}

open Matrix

def extract (k : Fin 3) (i : Fin 4) (H : Fin 4 → Bool → ℝ) : ℝ :=
  ![H 0 false + H 0 true - (H i false + H i true),
    H 0 false - H 0 true, 2 * H 0 false] k

theorem extract_sum {k : Fin 3} (H : Fin 4 → Bool → ℝ) (a : ℝ) (h : H 0 false = 2*a)
    (he : k = 0 → H 0 true = H 0 false)
    (ho : k = 1 → H 0 true = -H 0 false)
    (hc : k = 0 → (∑ i, (H i false + H i true)) = 0) :
    (∑ i : Fin 4, extract k i H) = 16 * a := by
  fin_cases k
  · have hu := hc rfl
    change (∑ i : Fin 4, (H 0 false + H 0 true - (H i false + H i true))) = _
    rw [Finset.sum_sub_distrib, hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, he rfl, h]
    norm_num
    ring
  · simp [extract, ho rfl, h]
    ring
  · simp [extract, h]
    ring

theorem identity (x : Point 2) (f : RealTest) : moved x 0 false f = f := by
  apply SchwartzMap.ext
  intro y
  have he : move x 0 false y = y := by simp [move, frame, Positive.turn]
  exact (congrArg (moved x 0 false f) he).symm.trans (moved_apply _ _ _ _ _)

theorem extract_orbit (hm : HasProducts μ) (P : Space μ) {k : Fin 3}
    (hs : Symmetry hm x f g k P) :
    (∑ i : Fin 4, extract k i (fun j s => ⟪P,oriented hm x f g j s⟫)) =
      16 * ⟪P,probe hm f g 0⟫ := by
  have hi : oriented hm x f g 0 false = neutral hm f g := by rw [oriented, identity, identity]
  refine extract_sum _ _ ?_ ?_ ?_ hs.cubic
  · rw [hi, neutral, Fin.sum_univ_two, inner_add_right, ← hs.color, two_mul]
  · intro hk; rw [hi]; exact hs.even hk
  · intro hk; rw [hi]; exact hs.odd hk

theorem sum_bound (hm : HasProducts μ) (P : Space μ) {k : Fin 3}
    (hs : Symmetry hm x f g k P) {D : ℝ}
    (he : ∀ i, ‖extract k i (fun j s => ⟪P,oriented hm x f g j s⟫)‖ ≤ 4*D) :
    ‖⟪P,probe hm f g 0⟫‖ ≤ D := by
  have hl := (norm_sum_le (Finset.univ : Finset (Fin 4))
    (fun i => extract k i (fun j s => ⟪P,oriented hm x f g j s⟫))).trans
      (Finset.sum_le_sum (fun i _ => he i))
  rw [extract_orbit hm P hs,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 16)] at hl
  norm_num at hl
  simpa only [Real.norm_eq_abs] using (show |⟪P,probe hm f g 0⟫| ≤ D by linarith)

theorem extract_integral (k : Fin 3) (i : Fin 4) {H : Fin 4 → Bool → Config 2 2 → ℝ}
    (h : ∀ j s, Integrable (H j s)) :
    extract k i (fun j s => ∫ y, H j s y) = ∫ y, extract k i (fun j s => H j s y) := by
  fin_cases k
  · change (∫ y, H 0 false y) + (∫ y, H 0 true y) -
      ((∫ y, H i false y) + (∫ y, H i true y)) =
      ∫ y, (H 0 false y + H 0 true y - (H i false y + H i true y))
    rw [← integral_add (h 0 false) (h 0 true), ← integral_add (h i false) (h i true)]
    exact (integral_sub ((h 0 false).add (h 0 true)) ((h i false).add (h i true))).symm
  · exact (integral_sub (h 0 false) (h 0 true)).symm
  · exact (integral_const_mul (2:ℝ) (H 0 false)).symm

theorem extract_mul (k : Fin 3) (i : Fin 4) (c : ℝ) (H : Fin 4 → Bool → ℝ) :
    extract k i (fun j s => c * H j s) = c * extract k i H := by
  fin_cases k <;> simp [extract] <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair
end
