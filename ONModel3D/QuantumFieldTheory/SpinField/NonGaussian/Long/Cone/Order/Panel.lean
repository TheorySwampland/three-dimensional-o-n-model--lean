module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Mass

/-! The panel as the common terminal weight of the active vertex. Its row has mass one, every window of radius below sixteen lies in the panel, and the products of clocks have bounded readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter QFTInfra.Foundation
open Bridge Bridge.Chain
open Threshold
open Height.Wave (Space)
open State (Window Arrival place potential)
open Relative.Probe (frame frame_mem)
open Relative (duration duration_pos Pristine)
open NearLeg (width)
open Bridge.Prediction (mem_observedSites observedSites)
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {M v : ℕ}
  {f h φ : Space → ℝ} {R p : ℝ} {l : List (Space → ℝ)} {x : ↥S.box}

theorem place_panel (hR : R < 16) (hx : ‖place v S.o x.val‖ ≤ R) : x ∈ S.panel v := by
  rw [mem_observedSites,frame_mem]
  intro j
  have hp : (0:ℝ) < 2^v := by positivity
  have hj : |((x.val j - S.o j : ℤ):ℝ)| < 16*2^v := by
    have h := (PiLp.norm_apply_le (place v S.o x.val) j).trans hx
    have he : place v S.o x.val j = ((x.val j - S.o j : ℤ):ℝ)/(2:ℝ)^v := by
      rw [Arrival.place_flat]
      rfl
    rw [he,Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp] at h
    exact h.trans_lt (mul_lt_mul_of_pos_right hR hp)
  have hz := abs_lt.mp hj
  push_cast at hz ⊢
  constructor
  · exact_mod_cast hz.1.le
  · exact_mod_cast hz.2

theorem raw_panel (hR : R < 16) (hf : Window f R) {B : ℝ} (hB : ∀ x, f x ≤ B) (x : ↥S.box) :
    ENNReal.ofReal (f (place v S.o x.val)) ≤ ENNReal.ofReal B * Adaptive.onPanel S v x := by
  by_cases hx : ‖place v S.o x.val‖ ≤ R
  · rw [Adaptive.onPanel,ite_eq_left (place_panel hR hx),mul_one]
    exact ENNReal.ofReal_le_ofReal (hB _)
  · rw [hf.outside _ (not_le.mp hx),ENNReal.ofReal_zero]
    exact zero_le

/-- The total from a start weight to the panel. -/
theorem panel_law (σ : ↥S.box → ℝ≥0∞) {X : Reading ↥S.box} (hX : Measurable X) :
    final S.graph σ [] (Adaptive.onPanel S v) X S.q =
      ∑ a, σ a * ∑ b ∈ S.panel v, Marked.total S.graph S.q a b X := by
  refine (final_law S.graph hX).trans (Finset.sum_congr rfl fun a _ => congrArg _ ?_)
  rw [← Finset.sum_subset (Finset.subset_univ (S.panel v)) fun x _ hx => by
    rw [Adaptive.onPanel,ite_eq_right hx,zero_mul]]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Adaptive.onPanel,ite_eq_left hb,one_mul,Marked.law_total _ _ _ _ hX]

/-- The total from the active vertex to the panel. -/
theorem source_law {X : Reading ↥S.box} (hX : Measurable X) :
    final S.graph (fun x => ENNReal.ofReal (active v S x)) [] (Adaptive.onPanel S v) X S.q =
      ENNReal.ofReal (S.row v)⁻¹ * ∑ b ∈ S.panel v, Marked.total S.graph S.q S.a b X := by
  rw [panel_law _ hX,Finset.sum_eq_single_of_mem S.a (Finset.mem_univ _) fun x _ hx => by
    rw [active,ite_eq_right hx,ENNReal.ofReal_zero,zero_mul],active,ite_eq_left rfl]

/-- One clock is at most a multiple of the relative time in the panel. -/
theorem spent_panel (hν : IsFreeBoundaryState betaChi ν) (h : S.Ready M v) (hM : 16 ≤ M)
    (hR : R < 16) (hφ : Window φ R) {B C : ℝ} (hB : 0 ≤ B) (hb : ∀ x, φ x ≤ B)
    (hC : width ν p v ≤ C * Qualification.amplitude ν (2^v)) {r : ↥S.box → ℝ} (hr : r ≤ S.q) :
    (medium hν v S h.intact.nonneg).spent φ r ≤
      B * C * Marked.unitTime (S.panel v) (duration ν p v) r := by
  have hA := Qualification.amplitude_pos hν (2^v)
  have hw := NearLeg.width_pos hν p v
  have hN : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have hclean (y : ↥S.box) (hy : y ∈ S.panel v) : S.q y = 1 := by
    refine h.intact.clean y ?_
    exact Bridge.Prediction.region_mono _ (Nat.mul_le_mul_right _ hM)
      (Relative.Probe.frame_outside S.o v ((mem_observedSites _ _ y).mp hy))
  have hs : (∑ y, φ (place v S.o y.val) * (S.q y - r y)) ≤ B * Marked.stay (S.panel v) r := by
    rw [Marked.stay,Finset.mul_sum,← Finset.sum_subset (Finset.subset_univ (S.panel v))
      fun y _ hy => by
        rw [hφ.outside _ (not_le.mp fun hy' => hy (place_panel hR hy')),zero_mul]]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [hclean y hy]
    exact mul_le_mul_of_nonneg_right (hb _) (sub_nonneg.mpr ((hr y).trans (hclean y hy).le))
  have hst : 0 ≤ Marked.stay (S.panel v) r := Finset.sum_nonneg fun y hy =>
    sub_nonneg.mpr ((hr y).trans (hclean y hy).le)
  change (∑ y : ↥S.box, φ (place v S.o y.val) * (S.q y - r y)) / (((2:ℝ)^v)^3 *
    Qualification.amplitude ν (2^v)) ≤ _
  rw [Marked.unitTime,duration]
  calc _ ≤ B * Marked.stay (S.panel v) r / (((2:ℝ)^v)^3 * Qualification.amplitude ν (2^v)) :=
        div_le_div_of_nonneg_right hs (mul_pos hN hA).le
    _ ≤ _ := by
      rw [mul_div_assoc,mul_assoc B]
      refine mul_le_mul_of_nonneg_left ?_ hB
      rw [mul_div_assoc',div_le_div_iff₀ (mul_pos hN hA) (mul_pos hN hw)]
      have := mul_le_mul_of_nonneg_left hC (mul_nonneg hst hN.le)
      linarith only [this]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
