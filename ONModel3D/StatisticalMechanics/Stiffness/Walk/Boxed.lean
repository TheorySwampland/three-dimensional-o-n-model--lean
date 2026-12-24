module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Label
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Value
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The marked kernel of a box, divided by the amplitude at its first site. It is a
continuous function of this amplitude, vanishes with it, and has the derivative of
the marked expansion, continuity/scalar-variance/transport.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set Filter ProbabilityTheory
open Color hiding climb rise
open Mark (Axes)
open Directional (adjacent)
open scoped InnerProductSpace Classical Topology ENNReal

variable {β : ℝ} {x y : Site} {Λ : Finset Site}
  {a : Site → ℝ}

/-- The divided marked kernel of a box as a function of the amplitude at its first site. -/
def reading (β : ℝ) (Λ : Finset Site) (a : Site → ℝ) (x y : Site) (t : ℝ) : ℝ :=
  if h : x ∈ Λ ∧ y ∈ Λ then Mark.marked (Color.inner β Λ) (outer β 0 Λ a) (Pi.single ⟨y, h.2⟩ 1) ⟨x, h.1⟩
    (update (Color.within Λ a) ⟨x, h.1⟩ t) / Mark.mass (Color.inner β Λ) (outer β 0 Λ a)
      (update (Color.within Λ a) ⟨x, h.1⟩ t) else 0

theorem boxKernel_reading (β : ℝ) (Λ : Finset Site) (a : Site → ℝ) (x y : Site) (t : ℝ) :
    boxKernel β 0 Λ (update a x t) x y = t * reading β Λ a x y t := by
  by_cases h : x ∈ Λ ∧ y ∈ Λ
  · rw [reading, dite_eq_left h, boxKernel_rise h.1 h.2]
  · rw [reading, dite_eq_right h, boxKernel_out β 0 _ h, mul_zero]

theorem reading_zero (β : ℝ) (Λ : Finset Site) (a : Site → ℝ) (x y : Site) :
    reading β Λ a x y 0 = 0 := by
  by_cases h : x ∈ Λ ∧ y ∈ Λ
  · rw [reading, dite_eq_left h, Mark.marked_zero (update_self _ _ _), zero_div]
  · rw [reading, dite_eq_right h]

theorem continuous_reading (β : ℝ) (Λ : Finset Site) (a : Site → ℝ) (x y : Site) :
    Continuous (reading β Λ a x y) := by
  by_cases h : x ∈ Λ ∧ y ∈ Λ
  · have h1 : reading β Λ a x y = fun t => Mark.marked (Color.inner β Λ) (outer β 0 Λ a)
        (Pi.single ⟨y, h.2⟩ 1) ⟨x, h.1⟩ (update (Color.within Λ a) ⟨x, h.1⟩ t) /
          Mark.mass (Color.inner β Λ) (outer β 0 Λ a) (update (Color.within Λ a) ⟨x, h.1⟩ t) :=
      funext fun t => dite_eq_left h
    rw [h1]
    exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_reading (inner_symm β Λ)
      (outer β 0 Λ a) (Color.within Λ a) ⟨x, h.1⟩ ⟨y, h.2⟩ t).continuousAt
  · have h1 : reading β Λ a x y = fun _ => 0 := funext fun t => dite_eq_right h
    rw [h1]
    exact continuous_const

theorem hasDerivAt_box (hx : 0 < a x) (hΛ : x ∈ Λ) (y : Site) :
    HasDerivAt (fun t => boxKernel β 0 Λ (update a x t) x y / t)
      ((if x = y then 1 else 0) + β * ∑ k ∈ adjacent x, boxKernel β 0 Λ a k y -
        boxKernel β 0 Λ a x y / a x * plusBox β 0 a Λ (torque β 0 a x)) (a x) := by
  by_cases hy : y ∈ Λ
  swap
  · have h0 (b : Site → ℝ) (k : Site) : boxKernel β 0 Λ b k y = 0 :=
      boxKernel_out β 0 b fun h => hy h.2
    simp only [h0, zero_div, Finset.sum_const_zero, mul_zero, zero_mul, add_zero, sub_zero]
    rw [ite_eq_right fun h : x = y => hy (h ▸ hΛ)]
    exact hasDerivAt_const _ _
  have hd := hasDerivAt_reading (inner_symm β Λ) (outer β 0 Λ a) (Color.within Λ a) ⟨x, hΛ⟩ ⟨y, hy⟩ (a x)
  have h1 : (fun t => boxKernel β 0 Λ (update a x t) x y / t) =ᶠ[𝓝 (a x)] fun t =>
      Mark.marked (Color.inner β Λ) (outer β 0 Λ a) (Pi.single ⟨y, hy⟩ 1) ⟨x, hΛ⟩
        (update (Color.within Λ a) ⟨x, hΛ⟩ t) / Mark.mass (Color.inner β Λ) (outer β 0 Λ a)
          (update (Color.within Λ a) ⟨x, hΛ⟩ t) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    rw [boxKernel_rise hΛ hy, mul_div_cancel_left₀ _ ht.ne']
  refine (hd.congr_of_eventuallyEq h1).congr_deriv ?_
  have hu : update (Color.within Λ a) ⟨x, hΛ⟩ (a x) = Color.within Λ a := update_eq_self (⟨x, hΛ⟩ : ↥Λ) _
  have h2 : ∑ k, Color.inner β Λ ⟨x, hΛ⟩ k * Mark.kernel (Color.inner β Λ) (outer β 0 Λ a) (Color.within Λ a) k
      ⟨y, hy⟩ = β * ∑ k ∈ adjacent x, boxKernel β 0 Λ a k y := by
    have h3 (k : ↥Λ) : Mark.kernel (Color.inner β Λ) (outer β 0 Λ a) (Color.within Λ a) k ⟨y, hy⟩ =
        boxKernel β 0 Λ a k.val y := (boxKernel_in β 0 _ k.property hy).symm
    simp only [h3]
    refine (sum_coupling β Λ x fun k => boxKernel β 0 Λ a k y).trans
      (congrArg (β * ·) (Finset.sum_filter_of_ne fun k _ hk => ?_))
    by_contra hn
    exact hk (boxKernel_out β 0 _ fun h => hn h.1)
  rw [hu, h2, strain_box hΛ, boxKernel_in β 0 a hΛ hy, Mark.kernel]
  have h5 : Color.within Λ a ⟨x, hΛ⟩ = a x := rfl
  have h6 : (if (⟨x, hΛ⟩ : ↥Λ) = ⟨y, hy⟩ then (1:ℝ) else 0) = if x = y then 1 else 0 :=
    if_congr ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩ rfl rfl
  rw [h5, h6]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
