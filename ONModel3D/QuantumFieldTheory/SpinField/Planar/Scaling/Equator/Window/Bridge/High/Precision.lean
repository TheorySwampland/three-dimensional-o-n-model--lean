module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Precision
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single reduction in radius fits the budget for the chosen
moment. The loss in the magnetic scale is bounded by a fourth root
of a quadratic polynomial in the normalized precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Window.Prediction
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord)
open Thermal.Dose (arm)

variable {Λ : Finset Site} {β C ν E : ℝ} {G : ℕ → ℝ} {R n : ℕ} {x : ↥Λ}
    {ι : Type} [Fintype ι]

def shrink (n : ℕ) (C ν E : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (8*(1+(((1+tariff n)*E)*C^2 / Profile.tolerance C ν)^2)))

theorem shrink_pos (n : ℕ) (C ν E : ℝ) : 0 < shrink n C ν E := by
  unfold shrink
  positivity

private theorem radius (h : Profile G C ν) (n R : ℕ) (E : ℝ) :
    ∃ s : ℕ, s ≤ R ∧
      (s = 0 ∨ ((1+tariff n)*E) / (((R:ℝ)+1)^3 * G R^2) ≤ Profile.precision G C ν s) ∧
      G s ≤ C * shrink n C ν E * G R := by
  obtain ⟨s,hsR,hp,hcost⟩ :=
    choose_radius R (E := ((1+tariff n)*E)*C^2) h.tolerance_pos
  refine ⟨s,hsR,hp.imp_right (h.room hsR),?_⟩
  have hC := zero_lt_one.trans_le h.one
  have hG := h.pos R
  have hd := shrink_pos n C ν E
  refine le_of_pow_le_pow_left₀ (n := 16) (by decide) (by positivity) ?_
  have ht : (shrink n C ν E)^16 =
      (8*(1+(((1+tariff n)*E)*C^2 / Profile.tolerance C ν)^2))^4 := by
    rw [show (16:ℕ) = 2*2*4 by decide,pow_mul,pow_mul,shrink,
      Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
  rw [mul_pow,mul_pow,ht]
  exact (h.sixteen hsR).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcost (by positivity)) (by positivity))

theorem at_precision (hn : 0 < n) (he : Even n) (hβ : β ∈ Set.Icc 0 betaChi)
    (h : Profile G C ν) (ha : ∀ t : ℕ, arm betaChi (box t) 0 ≤ G t)
    (A : Channel ↥Λ ι) (D : Finset ↥Λ) (ξ : Pattern 2 Λ)
    (hx : move x.val (box (R+1)) ⊆ Λ) (hD : ∀ y ∈ D, y.val ∉ move x.val (box R))
    (hA : ∀ k, 0 ≤ A.amp k)
    (hs : ∀ i, A.price i ≤ E / (((R:ℝ)+1)^3 * G R^2)) (i : Fin 2) :
    moment (hidden (freeGraph hβ.1 Λ) D ξ).toMeasure (A.input D ξ)
      (fun η => coord i x (splice D η ξ)) n ≤ (4*C*C*shrink n C ν E * G R)^n := by
  obtain ⟨s,hsR,hp,hcost⟩ := radius h n R E
  have hb : moment (hidden (freeGraph hβ.1 Λ) D ξ).toMeasure (A.input D ξ)
      (fun η => coord i x (splice D η ξ)) n ≤ (4*C*G s)^n := by
    rcases hp with h0|hp
    · rw [h0]
      refine ((frame A D ξ).test x i |>.moment_le _ (A.input_cont D ξ).measurable n).trans ?_
      exact pow_le_pow_left₀ zero_le_one (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) h.one) h.initial) n
    have hn' : move x.val (box (s+1)) ⊆ Λ :=
      (move_inside (by rw [gap_self]; omega : gap x.val x.val + (s+1) ≤ R+1)).trans hx
    have ht : move x.val (box s) ⊆ move x.val (box R) :=
      move_inside (by rw [gap_self]; omega)
    refine High.single hn he hβ h ha A D ξ hn' (fun y hy hy' => hD y hy (ht hy')) hA ?_ i
    intro j
    rw [mul_div_assoc] at hp
    exact (mul_le_mul_of_nonneg_left (hs j) (add_nonneg zero_le_one (tariff_nonneg n))).trans hp
  have hC := zero_lt_one.trans_le h.one
  have hG := h.pos s
  refine hb.trans (pow_le_pow_left₀ (by positivity) ?_ n)
  exact (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 4*C)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High
end
