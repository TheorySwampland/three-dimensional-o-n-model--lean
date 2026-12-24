module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Collide
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Remaining

/-! The responses which pay the separated tuples, as functions of the final radii of
the whole path. A two-leg response after the radii r is twice the time of the
continuation, and the continuation only lowers the radii further, so its time is
part of the time of the whole path. The sums over rings and over pads become one
largest cell or one clock, read on the continuation to the panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Arm Bridge.Chain Bridge.Chain.Adaptive Relative
open Bridge.Marked (stay)
open Dipole.Label (Far)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (betaChi_pos)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal

section
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E) {q r : I → ℝ}

/-- A function of the final radii on the continuation after r, as a stage of the prefix. -/
theorem law_stop {X : Reading I} (hX : Measurable X) (τ : I → ℝ≥0∞) (u : I) (r : I → ℝ) :
    ∑ b, τ b * ∫⁻ h, X (h 0) ∂Marked.law g r u b = stop g τ (fun s => X s * Z g s) u r / Z g r := by
  rw [stop,hop,ENNReal.div_eq_inv_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show (fun s => X s * Z g s) = Z g * X from funext fun s => mul_comm _ _,bare_act g hX r u b,
    Marked.law_total g r u b hX,mul_left_comm,← mul_assoc (Z g r)⁻¹,
    ENNReal.inv_mul_cancel (Z_pos g r).ne' (Z_top g r),one_mul]

/-- A two-leg response after r is twice the time of the continuation. -/
theorem pair_lintegral (hr : 0 ≤ r) (hrq : r ≤ q) (u b x : I) :
    ENNReal.ofReal (pairResponse g r u b x) ≤ 2 * ∫⁻ h, ENNReal.ofReal (q x - h 0 x) ∂Marked.law g r u b := by
  have := Marked.law_finite g u b hr
  have hi : Integrable (fun h : History I => r x - h 0 x) (Marked.law g r u b) :=
    (integrable_const _).sub (integrable_end g hr u b (continuous_apply x))
  have he : pairResponse g r u b x = 2 * ∫ h, r x - h 0 x ∂Marked.law g r u b := by
    rw [time_law g hr u b x]; ring
  rw [he,ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal hi (by
      filter_upwards [Marked.law_bound g u b hr] with h hh
      exact sub_nonneg.mpr (hh.2 x))]
  refine mul_le_mul' le_rfl (lintegral_mono fun h => ENNReal.ofReal_le_ofReal ?_)
  exact sub_le_sub_right (hrq x) _
end

variable {Λ : Finset Site}

open scoped Classical in
/-- The two-leg responses to the rings, against one largest cell. -/
theorem ring_stop {q r : ↥Λ → ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ 1) {Ball Pn : Finset ↥Λ}
    {j ic nc : ℕ} {o : Site} (hic : 2*2^j + 1 ≤ 2^ic) (hblock : ∀ y ∈ Ball, y.val ∈ block o (ic+nc))
    (hring : ∀ x ∈ Ball, ring Λ j x ⊆ Pn) (u : ↥Λ) :
    ∑ x ∈ Ball, ∑ z ∈ ring Λ j x, ENNReal.ofReal (pairResponse (freeGraph betaChi_pos.le Λ) r u z x) ≤
      54 * ∑ z ∈ Pn, ∫⁻ h, cellMax o ic nc (h 0) ∂Marked.law (freeGraph betaChi_pos.le Λ) r u z := by
  set G := freeGraph betaChi_pos.le Λ
  have h₁ : ∑ x ∈ Ball, ∑ z ∈ ring Λ j x, ENNReal.ofReal (pairResponse G r u z x) =
      ∑ z ∈ Pn, ∑ x ∈ Ball.filter (fun x => z ∈ ring Λ j x), ENNReal.ofReal (pairResponse G r u z x) := by
    have h₂ (x : ↥Λ) (hx : x ∈ Ball) : ∑ z ∈ ring Λ j x, ENNReal.ofReal (pairResponse G r u z x) =
        ∑ z ∈ Pn, if z ∈ ring Λ j x then ENNReal.ofReal (pairResponse G r u z x) else 0 := by
      rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr (hring x hx)]
    rw [Finset.sum_congr rfl h₂,Finset.sum_comm]
    simp only [Finset.sum_filter]
  rw [h₁,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  refine (Finset.sum_le_sum fun x _ => pair_lintegral G hr hrq u z x).trans ?_
  rw [← Finset.mul_sum,← lintegral_finsetSum _ fun x _ =>
    (show Measurable fun h : History ↥Λ => q x - h 0 x by fun_prop).ennreal_ofReal,
    show (54:ℝ≥0∞) = 2 * 27 by norm_num,mul_assoc,
    ← lintegral_const_mul (f := fun h : History ↥Λ => cellMax o ic nc (h 0)) _
      ((measurable_cellMax o ic nc).comp (measurable_pi_apply 0))]
  refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
  filter_upwards [Marked.law_bound G u z hr] with h hh
  have hs1 : h 0 ≤ 1 := hh.2.trans (hrq.trans hq)
  refine le_trans ?_ (close_le hs1 hic hblock z.val)
  refine (Finset.sum_le_sum fun x _ => ENNReal.ofReal_le_ofReal (sub_le_sub_right (hq x) _)).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => zero_le
  obtain ⟨hxB,hz⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hxB,?_⟩
  unfold Far
  push Not
  have h₂ := (mem_ring.mp hz).2
  rw [dist_eq_norm]
  push_cast
  linarith

/-- The two-leg responses to the pads of a ball, against one clock of the whole path. -/
theorem pad_stop {q r : ↥Λ → ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) (h0 : (0:Site) ∈ Λ) {Ball Pn : Finset ↥Λ}
    {e : Site} (he : ∀ y ∈ Ball, y.val + e ∈ points Pn) (u : ↥Λ) :
    ∑ y ∈ Ball, ∑ x ∈ Ball, ENNReal.ofReal (pairResponse (freeGraph betaChi_pos.le Λ) r u
      (retract h0 (y.val + e)) x) ≤
      2 * ∑ z ∈ Pn, ∫⁻ h, ∑ x ∈ Ball, ENNReal.ofReal (q x - h 0 x)
        ∂Marked.law (freeGraph betaChi_pos.le Λ) r u z := by
  classical
  set G := freeGraph betaChi_pos.le Λ
  set F : ↥Λ → ℝ≥0∞ := fun z => ∫⁻ h, ∑ x ∈ Ball, ENNReal.ofReal (q x - h 0 x) ∂Marked.law G r u z
  have h₁ (y : ↥Λ) : ∑ x ∈ Ball, ENNReal.ofReal (pairResponse G r u (retract h0 (y.val + e)) x) ≤
      2 * F (retract h0 (y.val + e)) := by
    refine (Finset.sum_le_sum fun x _ => pair_lintegral G hr hrq u _ x).trans ?_
    rw [← Finset.mul_sum,← lintegral_finsetSum _ fun x _ =>
      (show Measurable fun h : History ↥Λ => q x - h 0 x by fun_prop).ennreal_ofReal]
  refine (Finset.sum_le_sum fun y _ => h₁ y).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul' le_rfl ?_
  have hinj : Set.InjOn (fun y : ↥Λ => retract h0 (y.val + e)) Ball := by
    intro y hy y' hy' hyy
    have := congrArg Subtype.val hyy
    simp only at this
    rw [retract_val h0 (points_mem (he y hy)),retract_val h0 (points_mem (he y' hy'))] at this
    exact Subtype.ext (add_right_cancel this)
  rw [← Finset.sum_image (f := F) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => zero_le
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
  exact in_set h0 (he y hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
