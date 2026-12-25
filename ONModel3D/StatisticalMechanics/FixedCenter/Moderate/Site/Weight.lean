module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.First
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Hardy

/-! The equal charge part of an unread pendant from below, and the weighted inequality for
the linear term of one reading, moderate.md, section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b c : Fin N}
  {β : ℝ} (p : Site →+ T) {s h : ℝ} (x : T) (hab : a ≠ b) {R : Finset (Vertex T)}
  (σ : Vertex T → Spin N) (hx : .inr x ∉ R) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1)
  (hh : 0 ≤ h) (hh1 : h ≤ 1) {ψ : ℝ → ℝ}

omit [DecidableEq T] in
theorem pendant_energy (β : ℝ) (s h : ℝ) : pendantAction β p a b s h =
    Large.Plane.energy a source (sink p) (strength β) (load h)
      (fun τ : Vertex T → Spin N => s * ∑ y, planar a b (τ (.inr y))) := by
  funext τ
  rw [pendantAction, Large.Plane.energy, projection, Fintype.sum_sum_type]
  simp only [load, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add,
    Finset.mul_sum]

include hβ hh in
/-- The equal charge part lies above every tangent of the fourth power. -/
theorem seen_tangent {φ g : Spin N → ℝ} (hφ : Continuous φ) (hg : Continuous g)
    (h0 : ∀ t, 0 ≤ φ t) (hφ' : ∀ t z, φ (joinSpin hab (spinProj a b t, z)) = φ t)
    (hg' : ∀ t z, g (joinSpin hab (spinProj a b t, z)) = g t) :
    seen β p s h x hab R σ (fun t => (4 * g t ^ 3 * t.val a - 3 * g t ^ 4) * φ t) ≤
      seen β p s h x hab R σ (fun t => (t.val a ^ 2 - t.val b ^ 2) * φ t) := by
  have hH := continuous_pendant (N := N) (a := a) (b := b) β p s h
  have hv : Large.Plane.Visible hab
      (fun τ : Vertex T → Spin N => s * ∑ y, planar a b (τ (.inr y))) := fun τ z => by
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    rw [planar, planar, ← Large.Plane.radius_sq hab, ← Large.Plane.radius_sq hab,
      Large.Plane.radius_place]
  have hc : Continuous (fun τ : Vertex T → Spin N => s * ∑ y, planar a b (τ (.inr y))) :=
    continuous_const.mul (continuous_finsetSum _ fun _ _ =>
      continuous_planar.comp (continuous_apply _))
  have hl (i : Vertex T) : 0 ≤ load h i := by
    rcases i with i | i
    · exact le_rfl
    · exact hh
  have h1 := split_tangent hab R σ (u := source) (v := sink p) (J := strength β) (h := load h)
    (strength_nonneg hβ) hl hv hc (.inr x) hφ hg h0 hφ' hg'
  rw [← pendant_energy p β s h] at h1
  have hF : Continuous fun t : Spin N => (4 * g t ^ 3 * t.val a - 3 * g t ^ 4) * φ t :=
    (((continuous_const.mul (hg.pow 3)).mul (continuous_spin a)).sub
      (continuous_const.mul (hg.pow 4))).mul hφ
  have hG : Continuous fun t : Spin N => (t.val a ^ 2 - t.val b ^ 2) * φ t :=
    (((continuous_spin a).pow 2).sub ((continuous_spin b).pow 2)).mul hφ
  refine le_of_eq_of_le (look_eq hab R σ hH (hF.comp (continuous_apply (Sum.inr x))))
    (le_of_le_of_eq ?_ (look_eq hab R σ hH (hG.comp (continuous_apply (Sum.inr x)))).symm)
  exact div_le_div_of_nonneg_right h1 (integral_nonneg fun _ => (Real.exp_pos _).le)

theorem outer_join (hca : c ≠ a) (hcb : c ≠ b) (t : Spin N) (z : Circle) :
    (joinSpin hab (spinProj a b t, z)).val c = t.val c := joinSpin_other hab _ _ c hca hcb

include hx hβ hs hs1 hh hh1 in
/-- The equal charge part has the fourth power of the magnetization as a lower bound. -/
theorem split_lower (hca : c ≠ a) (hcb : c ≠ b) (hψ : Continuous ψ) (h0 : ∀ y, 0 ≤ ψ y) :
    Real.exp (-43) * gaze β p s h x hab σ R ^ 4 *
        ∫ t, (1 - t.val c ^ 2) ^ 4 * ψ (t.val c) ∂sphereLaw N ≤
      seen β p s h x hab R σ (fun t => (t.val a ^ 2 - t.val b ^ 2) * ψ (t.val c)) := by
  let X := gaze β p s h x hab σ R
  have hX : 0 ≤ X := gaze_nonneg p x hab σ hx hβ hs hs1 hh hh1
  let δ := Real.exp (-12)
  have hδ : 0 < δ := Real.exp_pos _
  let r (y : ℝ) : ℝ := δ * X * (1 - y ^ 2)
  have hp : Continuous fun y : ℝ => 1 - y ^ 2 := continuous_const.sub (continuous_id.pow 2)
  have hr : Continuous r := continuous_const.mul hp
  have hc := continuous_spin (N := N) c
  have h1 := seen_tangent (β := β) (s := s) (h := h) (R := R) p x hab σ hβ hh
    (φ := fun t => ψ (t.val c)) (g := fun t => r (t.val c)) (hψ.comp hc) (hr.comp hc)
    (fun t => h0 _) (fun t z => by rw [outer_join hab hca hcb])
    (fun t z => by rw [outer_join hab hca hcb])
  refine le_trans ?_ h1
  let A (y : ℝ) : ℝ := (1 - y ^ 2) ^ 3 * ψ y
  let B (y : ℝ) : ℝ := (1 - y ^ 2) ^ 4 * ψ y
  have hA : Continuous A := (hp.pow 3).mul hψ
  have hB : Continuous B := (hp.pow 4).mul hψ
  have he : seen β p s h x hab R σ
      (fun t => (4 * r (t.val c) ^ 3 * t.val a - 3 * r (t.val c) ^ 4) * ψ (t.val c)) =
      4 * (δ * X) ^ 3 * seen β p s h x hab R σ (fun t => t.val a * A (t.val c)) -
        3 * (δ * X) ^ 4 * seen β p s h x hab R σ (fun t => B (t.val c)) := by
    have hF : Continuous fun t : Spin N => t.val a * A (t.val c) :=
      (continuous_spin a).mul (hA.comp hc)
    have hG : Continuous fun t : Spin N => B (t.val c) := hB.comp hc
    rw [← seen_const_mul β p s h x hab σ hx _ hF, ← seen_const_mul β p s h x hab σ hx _ hG,
      ← seen_sub β p s h x hab σ hx (F := fun t => 4 * (δ * X) ^ 3 * (t.val a * A (t.val c)))
        (G := fun t => 3 * (δ * X) ^ 4 * B (t.val c)) (continuous_const.mul hF)
        (continuous_const.mul hG)]
    refine congrArg (seen β p s h x hab R σ) (funext fun t => ?_)
    simp only [r, A, B]
    ring
  rw [he]
  let S := ∫ t : Spin N, B (t.val c) ∂sphereLaw N
  have hS : 0 ≤ S := integral_nonneg fun t => mul_nonneg (by positivity) (h0 _)
  have ha : Continuous fun y => |A y| := hA.abs
  have h2 : Real.exp (-7) * X * S ≤ seen β p s h x hab R σ (fun t => t.val a * A (t.val c)) := by
    have hq (t : Spin N) : |A (t.val c)| = A (t.val c) := abs_of_nonneg
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr (spin_sq_le t c)) 3) (h0 _))
    have h3 := (first_bounds (β := β) (s := s) (h := h) p x hab σ hx hβ hs hs1 hh hh1 hca.symm ha
      fun y => abs_nonneg _).1
    simp only [hq] at h3
    refine le_of_eq_of_le ?_ h3
    refine congrArg _ (integral_congr_ae (ae_of_all _ fun t => ?_))
    simp only [A, B]
    ring
  have h4 : seen β p s h x hab R σ (fun t => B (t.val c)) ≤ Real.exp 5 * S :=
    (seen_bounds p x hab σ hx hs hs1 hh hh1 (hB.comp hc) fun t =>
      mul_nonneg (by positivity) (h0 _)).2
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * (δ * X) ^ 3)
  have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 3 * (δ * X) ^ 4)
  have e1 : δ ^ 3 * Real.exp (-7) = Real.exp (-43) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    norm_num
  have e2 : δ ^ 4 * Real.exp 5 = Real.exp (-43) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    norm_num
  change Real.exp (-43) * X ^ 4 * S ≤ _
  have e3 : 4 * (δ * X) ^ 3 * (Real.exp (-7) * X * S) = 4 * (Real.exp (-43) * X ^ 4 * S) := by
    rw [← e1]
    ring
  have e4 : 3 * (δ * X) ^ 4 * (Real.exp 5 * S) = 3 * (Real.exp (-43) * X ^ 4 * S) := by
    rw [← e2]
    ring
  rw [e3] at h5
  rw [e4] at h6
  linarith only [h5, h6]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site
end
