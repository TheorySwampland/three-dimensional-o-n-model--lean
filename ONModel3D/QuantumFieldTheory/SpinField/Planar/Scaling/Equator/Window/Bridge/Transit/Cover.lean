module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Protect

/-! Sum the entrance inequalities over the middle of the belt.
Every positive-mass spatial word is counted at least once per
tested level, including after weighting the occupation law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open StatisticalMechanics Finset MeasureTheory
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (History freeGraph)
open NonGaussian.Relative (Clock)
open Ramp (Gap ball)
open Ramp.Budget.Geometry (corner belt)
open Record.Contact (around)

variable {c : Site} {R s : ℕ} {D Λ : Finset Site} {a b : ↥Λ}

local notation "G" => freeGraph betaChi_pos.le Λ
local notation "μ" => NonGaussian.Bridge.Occupation.law G a b

theorem many_ae (g : Gap c R D) (hs : 1 ≤ s)
    (ha : a.val ∈ ball c R g.low) (hb : b.val ∉ ball c R g.high) :
    ∀ᵐ h ∂μ, levels g s ≤ (near g s (Mesh.visited (h 0))).card := by
  let S := {u : Finset ↥Λ | ¬levels g s ≤ (near g s u).card}
  rw [ae_iff]
  refine (Mesh.law_support G a b S).symm.trans ?_
  refine tsum_eq_zero_iff.mpr fun w => ?_
  by_cases hw : NonGaussian.Bridge.ordinary G 1 a b w = 0
  · exact Set.indicator_apply_eq_zero.mpr (fun _ => hw)
  exact Set.indicator_of_notMem (s := {w : List ↥Λ | w.toFinset ∈ S})
    (a := w) (fun h => h (many g hs hw ha hb)) _

theorem count_laplace (g : Gap c R D) (hs : 1 ≤ s)
    (ha : a.val ∈ ball c R g.low) (hb : b.val ∉ ball c R g.high)
    (F : Clock (History ↥Λ)) {t : ℝ} (ht : 0 ≤ t) :
    (levels g s:ℝ) * laplace μ F (belt g) t ≤
      ∑ z ∈ centers g s, ∫ h in touches (around (corner s z) s), weight F (belt g) t h ∂μ := by
  let W := weight F (belt g) t
  let T := fun z => touches (Λ := Λ) (around (corner s z) s)
  have hi := weight_integrable μ F (belt g) ht
  have hm (z) (_ : z ∈ centers g s) : Integrable ((T z).indicator W) μ :=
    hi.indicator (measurable_touches _)
  unfold laplace
  simp_rw [← integral_indicator (measurable_touches _)]
  rw [← integral_finsetSum _ hm,← integral_const_mul]
  refine integral_mono_ae (hi.const_mul _) (integrable_finsetSum _ hm) ?_
  filter_upwards [many_ae g hs ha hb] with h hh
  have hp := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh : (levels g s:ℝ) ≤ _)
    (weight_pos F (belt g) t h).le
  refine hp.trans_eq ?_
  unfold near
  rw [← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : ∃ i ∈ Mesh.visited (h 0), i.val ∈ around (corner s z) s
  · rw [ite_eq_left hz,Set.indicator_of_mem (show h ∈ T z from hz)]
  rw [ite_eq_right hz,Set.indicator_of_notMem (show h ∉ T z from hz)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
