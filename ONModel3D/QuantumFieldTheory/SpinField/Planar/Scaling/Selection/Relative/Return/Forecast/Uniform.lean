module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Volume
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! First fix the finite true spin record, then take the finite
graph large. Inside those quantifiers the estimate is uniform
over both possible report supports, even when the tables are
chosen after the exact record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Finset Filter UniqueCFT.Entropy
open NonGaussian (betaChi boxSum twoPoint)
open NonGaussian.Threshold (betaChi_pos boxSum_pos axial boxDensity)
open Equator.Window Equator.Window.Ramp
open Equator.Window.Bridge (Layout panel panel_price panel_sq panel_nonneg miss)
open Equator.Window.Prediction (magnetic magnetic_pos magnetic_sq)
open Thermal.Infrared.Panel.White.Bridge.Limit (empty)

variable {Λ J P Q U : Finset Site} {L R : Panel} {M d β : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ}
    {f g : Ramp.Channel.Field → ℝ}

open Equator.Arm.Opening.Guard.Hole (mem_cube)
open Critical (pointDecayConstant_pos)

theorem height_distance {x y : Site} (hx : 8*(s:ℤ) ≤ x 0) (hy : y 0 ≤ -8*(s:ℤ)) :
    16*(s:ℝ) ≤ ‖y-x‖ := by
  refine le_trans ?_ (norm_le_pi_norm (y-x) 0)
  rw [Pi.sub_apply,Int.norm_eq_abs]
  have h : (16:ℝ)*s ≤ -((y 0 - x 0 : ℤ):ℝ) := by
    exact_mod_cast (show 16*(s:ℤ) ≤ -(y 0-x 0) by omega)
  exact h.trans (neg_le_abs _)

private theorem restrict_total (hν : IsFreeBoundaryState betaChi ν)
    {A B : Finset Site} (hl : L.support ⊆ A) (hr : R.support ⊆ B)
    (J Λ : Finset Site) (β : ℝ) :
    missedTotal ν J Λ β L R ≤ ∑ x ∈ A, ∑ y ∈ B, missed ν J Λ β x y := by
  unfold missedTotal
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hl fun x _ _ => ?_)
  · exact sum_le_sum fun i _ =>
      sum_le_sum_of_subset_of_nonneg hr (fun j _ _ => missed_nonneg hν J Λ β i j)
  exact sum_nonneg fun y _ => missed_nonneg hν J Λ β x y

theorem uniform (hν : IsFreeBoundaryState betaChi ν) :
    ∃ κ > (0:ℝ), ∀ β ∈ Set.Ioo (0:ℝ) 1, ∀ K : ℝ, 1 ≤ K → ∃ C > (0:ℝ),
      ∀ (p : Site) (B s h : ℕ), 1 ≤ B → 1 ≤ s → 1 ≤ h →
      ∀ᶠ m : ℕ in atTop, ∀ᶠ Λ : Finset Site in atTop,
      ∀ L R : Panel, L.support ⊆ box (B*s) → R.support ⊆ box (B*s) →
      (∀ x ∈ L.support, 8*(s:ℤ) ≤ x 0) → (∀ y ∈ R.support, y 0 ≤ -8*(s:ℤ)) →
      ∀ M : ℝ, 1 ≤ M →
        4*(M/boxSum ν s)^2 * factor ν K M β s * missedTotal ν (record p h (box m)) Λ β L R ≤
          C * (B:ℝ)^6 * M^4 * ((h:ℝ)/s)^((2+κ)*β) := by
  obtain ⟨κ,hκ,h⟩ := Return.volume hν
  refine ⟨κ,hκ,fun β hβ K hK => ?_⟩
  obtain ⟨C,hC,hm⟩ := h β hβ
  have hk := zero_lt_one.trans_le hK
  have hD : 0 < scaleConstant K := by
    have := pointDecayConstant_pos
    unfold scaleConstant
    positivity
  refine ⟨C*scaleConstant K,mul_pos hC hD,?_⟩
  intro p B s t hB hs ht
  let U := (box (B*s)).filter fun x => 8*(s:ℤ) ≤ x 0
  let V := (box (B*s)).filter fun x => x 0 ≤ -8*(s:ℤ)
  have hbox {S : Finset Site} (hS : S ⊆ box (B*s)) : S ⊆ move 0 (box (B*s)) :=
    fun x hx => mem_cube.mpr (by simpa only [sub_zero] using hS hx)
  have he := hm B s t hB hs ht (U := U) (V := V) (p := p)
    (hbox (filter_subset _ _)) (hbox (filter_subset _ _))
    (fun x hx => by have := (mem_filter.mp hx).2; omega)
    (fun y hy => by have := (mem_filter.mp hy).2; omega)
    (fun x hx y hy => (show (s:ℝ) ≤ 16*s by linarith [Nat.cast_nonneg (α := ℝ) s]).trans
      (height_distance (mem_filter.mp hx).2 (mem_filter.mp hy).2))
  filter_upwards [he] with m hm
  filter_upwards [hm] with Λ hΛ
  intro L R hL hR hl hr M hM
  have hu : L.support ⊆ U := fun x hx => mem_filter.mpr ⟨hL hx,hl x hx⟩
  have hv : R.support ⊆ V := fun y hy => mem_filter.mpr ⟨hR hy,hr y hy⟩
  let W := ((t:ℝ)/s)^((2+κ)*β)
  let D := 4*(M/boxSum ν s)^2 * factor ν K M β s
  have hW : 0 ≤ W := Real.rpow_nonneg (by positivity) _
  have hD₀ : 0 ≤ D := mul_nonneg (by positivity) (factor_nonneg hν hK _ _ _)
  have hf := (restrict_total hν hu hv (record p t (box m)) Λ β).trans hΛ
  refine (mul_le_mul_of_nonneg_left hf hD₀).trans ?_
  calc
    D * (C * (B:ℝ)^6 * (s:ℝ)^6 * axial ν s ^ β * W) =
        C * (B:ℝ)^6 * W * (D * (s:ℝ)^6 * axial ν s ^ β) := by ring
    _ ≤ C * (B:ℝ)^6 * W * (scaleConstant K * M^4) :=
      mul_le_mul_of_nonneg_left (cancel hν hK hM hβ hs) (by positivity)
    _ = _ := by unfold W; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
