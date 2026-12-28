module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Leg.Orient
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Entropy and area cost of a single tangential step -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Leg

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Slot Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {r l e a δ η K b C d : ℝ} {z : ℂ} {ω : Circle × ℂ}

open Slot.Step
variable {A B H G X Z : Set ℂ} {F : Frame}

open Step.Jump
variable {s t : ℝ}

theorem Fit.area (j : Side) (h : Fit r s Z A B) (hr : 0 < r) (hs : 0 < s) :
    volume.real (view j ⁻¹' B \ view j ⁻¹' A) ≤ 21760*s^3*r^2 := by
  let P := Ioo (-(5*s*r)) (5*s*r) ×ˢ Ioo (r-1088*s^2*r) (r+1088*s^2*r)
  have hp : view j ⁻¹' B \ view j ⁻¹' A ⊆ Complex.measurableEquivRealProd ⁻¹' P := by
    intro z hz
    obtain ⟨_,hx,hy⟩ := h.owed (show view j z ∈ B \ A from hz)
    have he : |z.im-r-(panel r s).graph ((panel r s).x (view j z))| < 1024*s^2*r := hy
    obtain ⟨h₁,h₂⟩ := level r s hr (view j z)
    change z.re ∈ Ioo _ _ ∧ z.im ∈ Ioo _ _
    have h₀ := (strip ..).mp hx
    have hz' : |z.re| < 5*s*r := by
      rw [← along_abs j]
      change 3*s*r < -along j z ∧ -along j z < 5*s*r at h₀
      exact abs_lt.mpr ⟨by linarith only [h₀],by linarith only [h₀,mul_pos hs hr]⟩
    refine ⟨abs_lt.mp hz',?_,?_⟩ <;>
      linarith only [abs_lt.mp he,h₁,h₂,mul_pos (sq_pos_of_pos hs) hr]
  have hq : volume (Complex.measurableEquivRealProd ⁻¹' P) =
      ((volume : Measure ℝ).prod volume) P :=
    Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv _
  unfold P at hq
  have hf : volume (Complex.measurableEquivRealProd ⁻¹' P) ≠ ⊤ := by
    rw [hq,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine (measureReal_mono hp hf).trans_eq ?_
  rw [measureReal_def,hq,← measureReal_def,measureReal_prod_prod,Real.volume_real_Ioo,
    Real.volume_real_Ioo,max_eq_left (by linarith only [mul_pos hs hr] :
      0 ≤ 5*s*r - -(5*s*r))]
  rw [max_eq_left (by linarith only [mul_pos (sq_pos_of_pos hs) hr] :
    0 ≤ r+1088*s^2*r - (r-1088*s^2*r))]
  ring

theorem Fit.next_subset (h : Fit r s Z A B) (hr : 0 < r) (hs : 0 < s)
    (ha : A ⊆ Z) : nextSet r s A ⊆ Z :=
  union_subset (sdiff_subset.trans ha) (sdiff_subset.trans ((zone_room hr hs).trans h.space))

theorem Fit.jump (j : Side) (h : Fit r s Z A B) (hr : 0 < r) (ht : 0 < s) (hu : s ≤ 1/65536)
    (hs : Submodular S) (he : ExteriorMonotone S)
    (hz : Sweep.Window Z) (ha : Sweep.Window A) (ha' : A ⊆ Z) :
    toll S (view j ⁻¹' Z) (view j ⁻¹' A) (view j ⁻¹' nextSet r s A) ≤
      (oriented j r s).reading S := by
  refine move hs he (window_view j hz) (window_view j ha)
    (window_view j (next_window hr ht hu ha)) (preimage_mono ha')
    (preimage_mono (h.next_subset hr ht ha')) (oriented_test j hr ht hu).regular.measurable
    ?_ ?_ ?_ ?_
  · rw [oriented_zone]
    exact preimage_mono ((zone_room hr ht).trans h.space)
  · rw [oriented_lower]
    exact preimage_mono h.base
  · rw [oriented_upper]
    apply Disjoint.preimage
    exact disjoint_left.mpr fun z hv hw =>
      hw.elim (fun h₁ => h₁.2 hv.1.1) fun h₁ => h₁.2 hv
  rw [oriented_band,← preimage_sdiff]
  apply preimage_mono
  rintro z ⟨ha₀,h₀⟩
  have hd := ha₀.resolve_left fun hv => h₀ hv.1
  by_contra hu'
  rcases lt_or_ge ((panel r s).y z) ((panel r s).graph ((panel r s).x z)) with hl|hl
  · exact h₀ (h.base ⟨⟨hd.1,hl⟩,hu'⟩)
  exact hd.2 ⟨⟨hd.1,hl⟩,hu'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Leg
end
