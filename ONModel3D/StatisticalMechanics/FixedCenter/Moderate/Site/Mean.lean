module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Pull
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Sphere

/-! Conditional means of functions of an unread pendant, moderate.md, section 4. They are
the means against the averaged one-site weight, and the coordinate along the field with
an even factor is compared with its own mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b c : Fin N}
  (β : ℝ) (p : Site →+ T) (s h : ℝ) (x : T) (hab : a ≠ b) (R : Finset (Vertex T))
  (σ : Vertex T → Spin N)

/-- The conditional mean of a function of the pendant at `x`. -/
def seen (F : Spin N → ℝ) : ℝ :=
  look hab (pendantAction β p a b s h) (fun τ => F (τ (.inr x))) R σ

omit [DecidableEq T] in
theorem continuous_pendant : Continuous (pendantAction (N := N) β p a b s h) :=
  ((Large.Plane.continuous_exchange source (sink p) (strength β)).add (continuous_const.mul
    (continuous_finsetSum _ fun _ _ => (continuous_spin a).comp (continuous_apply _)))).add
      (continuous_const.mul (continuous_finsetSum _ fun _ _ =>
        continuous_planar.comp (continuous_apply _)))

/-- The normalization of the averaged weight. -/
def total : ℝ := ∫ t, heap β p s h x hab R σ t ∂sphereLaw N

variable {R} (hx : .inr x ∉ R) {F G : Spin N → ℝ}

include hx in
theorem seen_eq (hF : Continuous F) : seen β p s h x hab R σ F =
    (∫ t, F t * heap β p s h x hab R σ t ∂sphereLaw N) / total β p s h x hab R σ := by
  have h1 := integral_pendant β p s h x hab R σ hx (F := fun _ => 1) continuous_const
  simp only [one_mul] at h1
  rw [seen, look_eq hab R σ (continuous_pendant β p s h) (F := fun τ => F (τ (.inr x)))
    (hF.comp (continuous_apply _)), integral_pendant β p s h x hab R σ hx hF, h1, total]

theorem heap_integrable (hF : Continuous F) :
    Integrable (fun t => F t * heap β p s h x hab R σ t) (sphereLaw N) :=
  sphere_integrable (hF.mul (continuous_heap β p s h x hab R σ))

include hx in
theorem seen_sub (hF : Continuous F) (hG : Continuous G) :
    seen β p s h x hab R σ (fun t => F t - G t) =
      seen β p s h x hab R σ F - seen β p s h x hab R σ G := by
  rw [seen_eq β p s h x hab σ hx hF, seen_eq β p s h x hab σ hx hG,
    seen_eq β p s h x hab σ hx (F := fun t => F t - G t) (hF.sub hG), ← sub_div]
  simp only [sub_mul]
  rw [integral_sub (heap_integrable β p s h x hab σ hF) (heap_integrable β p s h x hab σ hG)]

include hx in
theorem seen_add (hF : Continuous F) (hG : Continuous G) :
    seen β p s h x hab R σ (fun t => F t + G t) =
      seen β p s h x hab R σ F + seen β p s h x hab R σ G := by
  rw [seen_eq β p s h x hab σ hx hF, seen_eq β p s h x hab σ hx hG,
    seen_eq β p s h x hab σ hx (F := fun t => F t + G t) (hF.add hG), ← add_div]
  simp only [add_mul]
  rw [integral_add (heap_integrable β p s h x hab σ hF) (heap_integrable β p s h x hab σ hG)]

include hx in
theorem seen_const_mul (r : ℝ) (hF : Continuous F) :
    seen β p s h x hab R σ (fun t => r * F t) = r * seen β p s h x hab R σ F := by
  rw [seen_eq β p s h x hab σ hx hF, seen_eq β p s h x hab σ hx (F := fun t => r * F t)
    (continuous_const.mul hF)]
  simp only [mul_assoc, integral_const_mul, mul_div_assoc]

variable {β s h} (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)

include hs hs1 hh hh1 in
theorem total_bounds : Real.exp (-2) * mass β p s h x hab R σ ≤ total β p s h x hab R σ ∧
    total β p s h x hab R σ ≤ Real.exp 3 * mass β p s h x hab R σ := by
  have hc := sphere_integrable (continuous_heap β p s h x hab R σ)
  have hb := heap_bounds p x hab R σ hs hs1 hh hh1 (β := β)
  rw [total]
  constructor
  · simpa using integral_mono (integrable_const _) hc fun t => (hb t).1
  · simpa using integral_mono hc (integrable_const _) fun t => (hb t).2

include hs hs1 hh hh1 in
theorem total_pos : 0 < total β p s h x hab R σ :=
  (mul_pos (Real.exp_pos _) (mass_pos β p s h x hab R σ)).trans_le
    (total_bounds p x hab σ hs hs1 hh hh1).1

include hs hs1 hh hh1 hx in
/-- The conditional law has a density between two positive constants. -/
theorem seen_bounds (hF : Continuous F) (h0 : ∀ t, 0 ≤ F t) :
    Real.exp (-5) * ∫ t, F t ∂sphereLaw N ≤ seen β p s h x hab R σ F ∧
      seen β p s h x hab R σ F ≤ Real.exp 5 * ∫ t, F t ∂sphereLaw N := by
  have hz := total_pos (β := β) p x hab σ (R := R) hs hs1 hh hh1
  have ht := total_bounds (β := β) p x hab σ (R := R) hs hs1 hh hh1
  have hb := heap_bounds p x hab R σ hs hs1 hh hh1 (β := β)
  have hi := heap_integrable β p s h x hab σ hF (R := R)
  have hf := sphere_integrable hF
  have hI : 0 ≤ ∫ t, F t ∂sphereLaw N := integral_nonneg h0
  rw [seen_eq β p s h x hab σ hx hF, le_div_iff₀ hz, div_le_iff₀ hz]
  have h1 : (∫ t, F t ∂sphereLaw N) * (Real.exp (-2) * mass β p s h x hab R σ) ≤
      ∫ t, F t * heap β p s h x hab R σ t ∂sphereLaw N := by
    rw [← integral_mul_const]
    exact integral_mono (hf.mul_const _) hi fun t => mul_le_mul_of_nonneg_left (hb t).1 (h0 t)
  have h2 : ∫ t, F t * heap β p s h x hab R σ t ∂sphereLaw N ≤
      (∫ t, F t ∂sphereLaw N) * (Real.exp 3 * mass β p s h x hab R σ) := by
    rw [← integral_mul_const]
    exact integral_mono hi (hf.mul_const _) fun t => mul_le_mul_of_nonneg_left (hb t).2 (h0 t)
  have e1 : Real.exp (-2) = Real.exp (-5) * Real.exp 3 := by
    rw [← Real.exp_add]
    norm_num
  have e2 : Real.exp 3 = Real.exp 5 * Real.exp (-2) := by
    rw [← Real.exp_add]
    norm_num
  constructor
  · refine le_trans ?_ h1
    have h3 := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (Real.exp_pos (-5)).le hI)
    rw [e1]
    linarith only [h3]
  · refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left ht.1 (mul_nonneg (Real.exp_pos 5).le hI)
    rw [e2]
    linarith only [h3]

variable {φ ψ : Spin N → ℝ}

include hx in
theorem seen_odd (hφ : Continuous φ) (hr : ∀ t, φ (reflect a t) = φ t) :
    seen β p s h x hab R σ (fun t => t.val a * φ t) =
      (∫ t, φ t * odd β p s h x hab R σ t ∂sphereLaw N) / total β p s h x hab R σ := by
  rw [seen_eq β p s h x hab σ hx (F := fun t => t.val a * φ t)
    ((continuous_spin a).mul hφ), integral_odd p x hab R σ hφ hr]

include hβ hs hs1 hh hh1 in
theorem odd_nonneg (t : Spin N) : 0 ≤ odd β p s h x hab R σ t := by
  have h1 := lean_nonneg (β := β) (s := s) (h := h) p x hab R σ hβ hh
  have h2 := mul_nonneg hh (mass_pos β p s h x hab R σ).le
  refine le_trans ?_ (odd_bounds p x hab R σ hβ hs hs1 hh hh1 t).1
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (add_nonneg h1 h2)) (sq_nonneg _)

include hβ hs hs1 hh hh1 hx in
/-- Even factors keep their order under the coordinate along the field. -/
theorem seen_odd_mono (hφ : Continuous φ) (hr : ∀ t, φ (reflect a t) = φ t) (hψ : Continuous ψ)
    (hr' : ∀ t, ψ (reflect a t) = ψ t) (hl : ∀ t, φ t ≤ ψ t) :
    seen β p s h x hab R σ (fun t => t.val a * φ t) ≤
      seen β p s h x hab R σ (fun t => t.val a * ψ t) := by
  have ho := continuous_odd (β := β) (s := s) (h := h) p x hab R σ
  rw [seen_odd p x hab σ hx hφ hr, seen_odd p x hab σ hx hψ hr']
  exact div_le_div_of_nonneg_right (integral_mono (sphere_integrable (hφ.mul ho))
    (sphere_integrable (hψ.mul ho)) fun t => mul_le_mul_of_nonneg_right (hl t)
      (odd_nonneg p x hab σ hβ hs hs1 hh hh1 t)) (total_pos p x hab σ hs hs1 hh hh1).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site
end
