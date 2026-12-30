module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Forecast.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Classical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Realization
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For each fixed accuracy, a fixed multiple of the inverse spacing
is admissible throughout the late thermal rows. This suffices for
the lower bound on every bounded reading in those rows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer

theorem screens (h : Guard.Slit) : Screens :=
  fun _ hε => Guard.classical h one_pos hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Filter MeasureTheory UniqueCFT.Entropy StatisticalMechanics.PhaseDiagram
open Opening.Buffer (Screens Tail)
open Recovery.Plane.Contact (planePosition)
open Equator.Plane (place)
open scoped Topology

variable {β : ℕ → Length.Band} {S : LatticeFamily} {a z : ℕ → Spacing}
    {μ : FieldLaw 2} {K ε : ℝ}

theorem tail_bounded (h : Reheat.Realization S β a z μ) (hs : Screens) (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ B : Finset Sweep.Site,
      (∀ j ∈ B, ‖place j‖ ≤ K * (a i).val⁻¹) → Tail (β i) B ε := by
  obtain ⟨w,hw,hw',ht⟩ := hs (ε/2) (half_pos hε)
  let c := (2 * |K| + 1) / w
  have hc : 0 < c := by unfold c; positivity
  have he : 2*K ≤ w*c := by
    unfold c
    rw [mul_div_cancel₀ _ hw.ne']
    linarith only [le_abs_self K]
  have hr : Tendsto (fun i => (a i).val⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨h.fine,.of_forall fun i => (a i).property⟩)
  filter_upwards [(ht.scale hc).along hr h.mass] with i hi B hb
  have hi₀ := (inv_pos.mpr (a i).property).le
  refine Opening.Buffer.tail (β i) hε (mul_nonneg hc.le hi₀) hw' ?_ hi
  intro j hj
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hi₀)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb j hj) (by norm_num)

theorem loss_bound (h : Reheat.Realization S β a z μ) (hs : Screens)
    {D : Set ℂ} (hD : Bornology.IsBounded D ∨ Bornology.IsBounded Dᶜ)
    (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ b : Recovery.Plane.Hole.Reading, ∀ᶠ nk in atTop.curry atTop,
      (∫ σ, (b.value σ - expected (XY.freeState (β i))
        (a i) D b σ)^2 ∂(XY.freeState (β i)).toMeasure) -
        ε ≤ loss β a D b (i,nk) := by
  rcases hD with hD | hD
  · obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp hD
    filter_upwards [tail_bounded h hs (max K 0)
      (show 0 < (ε/2 / 32)^2 by positivity)] with i hi b
    obtain ⟨A,hA⟩ := sites_finite (a i) hD
    refine lower_finite β a D i b hA hε (hi A fun j hj => ?_)
    rw [← div_eq_mul_inv]
    exact Recovery.Plane.Arm.Collar.place_bounded (a i) j (le_max_right K 0)
      ((hK _ ((hA j).mp hj)).trans (le_max_left K 0))
  filter_upwards with i b
  obtain ⟨C,hC⟩ := sites_finite (a i) hD
  exact lower_cofinite β a D i b hC hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
