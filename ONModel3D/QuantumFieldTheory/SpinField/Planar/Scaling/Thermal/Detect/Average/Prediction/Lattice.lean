module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Precision
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Matched
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local moment estimates using the aligned response at the temperature of the row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Prediction

open Scaling.Equator.Window Scaling.Equator.Window.Prediction
open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord)
open Thermal.Dose (arm)

variable {Λ : Finset Site} {β C ν E : ℝ} {G : ℕ → ℝ} {R : ℕ} {x : ↥Λ}
    {ι : Type} [Fintype ι]

/-- One direction of one spin, after arbitrary exact pins outside a cube.
At each site only the sum of the precisions of all Gaussian reports matters. -/
theorem single (hβ : β ∈ Set.Icc 0 betaChi) (h : Profile G C ν)
    (ha : ∀ t : ℕ, arm β (box t) 0 ≤ G t)
    (A : Bridge.Channel ↥Λ ι) (D : Finset ↥Λ) (ξ : Pattern 2 Λ)
    (hn : move x.val (box (R+1)) ⊆ Λ) (hD : ∀ y ∈ D, y.val ∉ move x.val (box R))
    (hA : ∀ k, 0 ≤ A.amp k)
    (hs : ∀ i : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = i), A.amp k ^ 2 ≤
      Profile.precision G C ν R) (i : Fin 2) :
    moment (Bridge.hidden (freeGraph hβ.1 Λ) D ξ).toMeasure (A.input D ξ)
      (fun η => coord i x (splice D η ξ)) 16 ≤ (4*C * G R)^16 := by
  have he := (Infrared.Panel.White.Matched.budget hβ h (fun t _ => ha t) A D ξ hn hD hA hs).single univ i
  rw [table_eq] at he
  exact he

/-- The precision need not be small. One common shrinkage of the cube
costs at most the eighth power of the total normalized precision. -/
theorem at_precision (hβ : β ∈ Set.Icc 0 betaChi) (h : Profile G C ν)
    (ha : ∀ t : ℕ, arm β (box t) 0 ≤ G t)
    (A : Bridge.Channel ↥Λ ι) (D : Finset ↥Λ) (ξ : Pattern 2 Λ)
    (hn : move x.val (box (R+1)) ⊆ Λ) (hD : ∀ y ∈ D, y.val ∉ move x.val (box R))
    (hA : ∀ k, 0 ≤ A.amp k)
    (hs : ∀ i : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = i), A.amp k ^ 2 ≤
      E / (((R:ℝ)+1)^3 * G R^2)) (i : Fin 2) :
    moment (Bridge.hidden (freeGraph hβ.1 Λ) D ξ).toMeasure (A.input D ξ)
      (fun η => coord i x (splice D η ξ)) 16 ≤
        (4*C*C)^16 * (8*(1+(E*C^2 / Profile.tolerance C ν)^2))^4 * G R^16 := by
  obtain ⟨s,hsR,hp,hcost⟩ := choose_radius R (E := E*C^2) h.tolerance_pos
  have hb : moment (Bridge.hidden (freeGraph hβ.1 Λ) D ξ).toMeasure (A.input D ξ)
      (fun η => coord i x (splice D η ξ)) 16 ≤ (4*C*G s)^16 := by
    rcases hp with h0|hp
    · rw [h0]
      refine ((frame A D ξ).test x i |>.moment_le _ (A.input_cont D ξ).measurable 16).trans ?_
      exact pow_le_pow_left₀ zero_le_one (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) h.one) h.initial) 16
    have hn' : move x.val (box (s+1)) ⊆ Λ :=
      (move_inside (by rw [gap_self]; omega : gap x.val x.val + (s+1) ≤ R+1)).trans hn
    have ht : move x.val (box s) ⊆ move x.val (box R) :=
      move_inside (by rw [gap_self]; omega)
    exact Detect.Window.Prediction.single hβ h ha A D ξ hn' (fun y hy hy' => hD y hy (ht hy')) hA
      (fun j => (hs j).trans (h.room hsR hp)) i
  apply hb.trans
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (h.sixteen hsR) (by positivity)).trans ?_
  rw [mul_pow (4*C) C]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost (by positivity))
      (by positivity : 0 ≤ G R ^ 16)) (by positivity : 0 ≤ (4*C)^16)).trans_eq
    (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Prediction

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge

open Scaling.Equator.Window Scaling.Equator.Window.Bridge
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Prediction (coord observedSites)
open StatisticalMechanics.LayerBridge.Capacity (splice)
open Thermal.Dose (arm)
open Equator.Window.Prediction (Profile)
variable {Λ S J : Finset Site} {c x : Site} {β C ν E : ℝ} {G : ℕ → ℝ}
    {r m : ℕ} {K : Type} [Fintype K]

theorem room_estimate (hβ : β ∈ Set.Icc 0 betaChi) (h : Profile G C ν)
    (ha : ∀ t : ℕ, arm β (box t) 0 ≤ G t)
    (A : Channel ↥Λ K) (D : Finset ↥Λ) (hA : ∀ k, 0 ≤ A.amp k)
    (hE : 0 ≤ E)
    (he : ∀ x : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = x), A.amp k^2 ≤
      E / (((r:ℝ)+1)^3 * G r^2))
    (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : 2 * E * C^2 ≤ Equator.Window.Prediction.Profile.tolerance C ν * m)
    {a : ↥Λ} (hx : a.val ∉ S) (hi : a.val ∈ move c (box (2*r)))
    (hv : move c (box (4*r)) ⊆ Λ)
    (hD : ∀ y ∈ D, y.val ∉ move a.val (box (room r m S a.val))) (i : Fin 2) :
    A.estimate (freeGraph hβ.1 Λ) D (coord i a) 16 ≤
      expense C m ^ 2 * (G r ^ 2)^8 * root r S a.val ^ 168 := by
  refine le_trans ?_ (cost_scale h hr hm hx)
  refine A.estimate_bound _ _ (by decide : Even 16)
    (NonGaussian.Bridge.Prediction.coord_cont i a) (Channel.coord_bound i a) ?_
  intro ξ
  rcases (Nat.eq_zero_or_pos (room r m S a.val)) with ht|ht
  · have hd := NonGaussian.Bridge.Prediction.continuous_splice D
    have hF : Equator.Window.Prediction.Test (fun η => coord i a (splice D η ξ)) 1 :=
      ⟨((NonGaussian.Bridge.Prediction.coord_cont i a).comp
        (hd.comp (continuous_id.prodMk continuous_const))).measurable,fun _ => Channel.coord_bound ..⟩
    rw [ht]
    refine (hF.moment_le _ (A.input_cont D ξ).measurable 16).trans ?_
    exact pow_le_pow_left₀ zero_le_one
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by norm_num) h.one) h.initial) 16
  exact Detect.Window.Prediction.single hβ h ha A D ξ (cube_support hr hi hv) hD hA
    (fun z => (he z).trans (precision_room h hm ht hE hs)) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge
