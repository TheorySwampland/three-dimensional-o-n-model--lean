module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Stop

/-! Two-leg payments on the remaining graph. Each term is
read at the terminal radii of the same path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Chain Relative
open Long.Cone.Calm (pair_lintegral)
open Dipole.Label (Far)
open scoped ENNReal

variable {S : Arrival}

open scoped Classical in
/-- The two-leg responses to the rings, against one largest cell. -/
theorem ring_stop {q r : S.I → ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q ≤ 1) {Ball Pn : Finset S.I}
    {j ic nc : ℕ} {o : Site} (hic : 2*2^j + 1 ≤ 2^ic) (hblock : ∀ y ∈ Ball, (S.loc y) ∈ block o (ic+nc))
    (hring : ∀ x ∈ Ball, ring S j x ⊆ Pn) (u : S.I) :
    ∑ x ∈ Ball, ∑ z ∈ ring S j x, ENNReal.ofReal (pairResponse (S.graph) r u z x) ≤
      54 * ∑ z ∈ Pn, ∫⁻ h, cellMax S o ic nc (h 0) ∂Marked.law (S.graph) r u z := by
  set G := S.graph
  have h₁ : ∑ x ∈ Ball, ∑ z ∈ ring S j x, ENNReal.ofReal (pairResponse G r u z x) =
      ∑ z ∈ Pn, ∑ x ∈ Ball.filter (fun x => z ∈ ring S j x), ENNReal.ofReal (pairResponse G r u z x) := by
    have h₂ (x : S.I) (hx : x ∈ Ball) : ∑ z ∈ ring S j x, ENNReal.ofReal (pairResponse G r u z x) =
        ∑ z ∈ Pn, if z ∈ ring S j x then ENNReal.ofReal (pairResponse G r u z x) else 0 := by
      rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr (hring x hx)]
    rw [Finset.sum_congr rfl h₂,Finset.sum_comm]
    simp only [Finset.sum_filter]
  rw [h₁,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  refine (Finset.sum_le_sum fun x _ => pair_lintegral G hr hrq u z x).trans ?_
  rw [← Finset.mul_sum,← lintegral_finsetSum _ fun x _ =>
    (show Measurable fun h : History S.I => q x - h 0 x by fun_prop).ennreal_ofReal,
    show (54:ℝ≥0∞) = 2 * 27 by norm_num,mul_assoc,
    ← lintegral_const_mul (f := fun h : History S.I => cellMax S o ic nc (h 0)) _
      ((measurable_cellMax S o ic nc).comp (measurable_pi_apply 0))]
  refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
  filter_upwards [Marked.law_bound G u z hr] with h hh
  have hs1 : h 0 ≤ 1 := hh.2.trans (hrq.trans hq)
  refine le_trans ?_ (close_le (S := S) hs1 hic hblock (S.loc z))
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
theorem pad_stop {q r : S.I → ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) (h0 : Indexed S) {Ball Pn : Finset S.I}
    {e : Site} (he : ∀ y ∈ Ball, (S.loc y) + e ∈ Pn.image S.loc) (u : S.I) :
    ∑ y ∈ Ball, ∑ x ∈ Ball, ENNReal.ofReal (pairResponse (S.graph) r u
      (S.P ((S.loc y) + e)) x) ≤
      2 * ∑ z ∈ Pn, ∫⁻ h, ∑ x ∈ Ball, ENNReal.ofReal (q x - h 0 x)
        ∂Marked.law (S.graph) r u z := by
  classical
  set G := S.graph
  set F : S.I → ℝ≥0∞ := fun z => ∫⁻ h, ∑ x ∈ Ball, ENNReal.ofReal (q x - h 0 x) ∂Marked.law G r u z
  have h₁ (y : S.I) : ∑ x ∈ Ball, ENNReal.ofReal (pairResponse G r u (S.P ((S.loc y) + e)) x) ≤
      2 * F (S.P ((S.loc y) + e)) := by
    refine (Finset.sum_le_sum fun x _ => pair_lintegral G hr hrq u _ x).trans ?_
    rw [← Finset.mul_sum,← lintegral_finsetSum _ fun x _ =>
      (show Measurable fun h : History S.I => q x - h 0 x by fun_prop).ennreal_ofReal]
  refine (Finset.sum_le_sum fun y _ => h₁ y).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul' le_rfl ?_
  have hinj : Set.InjOn (fun y : S.I => S.P ((S.loc y) + e)) Ball := by
    intro y hy y' hy' hyy
    have := congrArg S.loc hyy
    simp only at this
    rw [h0.right (Finset.image_mono S.loc (Finset.subset_univ Pn) (he y hy)),h0.right (Finset.image_mono S.loc (Finset.subset_univ Pn) (he y' hy'))] at this
    exact h0.injective (add_right_cancel this)
  rw [← Finset.sum_image (f := F) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => zero_le
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
  exact h0.in_set (he y hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
