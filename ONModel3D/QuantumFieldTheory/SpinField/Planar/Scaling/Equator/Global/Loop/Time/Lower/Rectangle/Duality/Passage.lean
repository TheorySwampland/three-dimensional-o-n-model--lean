module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Sparse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed exponential budget gives a common passage across the time axis. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Set Filter Real
open Crossing (core_subset Match Passage)

private theorem scale_re (h : ℝ) (z : ℂ) : ((h : ℂ)*z).re = h*z.re := by
  simp [Complex.mul_re]

private theorem scale_im (h : ℝ) (z : ℂ) : ((h : ℂ)*z).im = h*z.im := by
  simp [Complex.mul_im]

private theorem scale_box {h : ℝ} (hh : 0 < h) :
    MapsTo (fun z : ℂ => (h : ℂ)*z) (Crossing.box 0 1 1) (Crossing.box 0 h h) := by
  intro z hz
  change 0 ≤ ((h : ℂ)*z).re ∧ ((h : ℂ)*z).re ≤ h ∧ |((h : ℂ)*z).im| ≤ h
  rw [scale_re,scale_im,abs_mul,abs_of_pos hh]
  exact ⟨mul_nonneg hh.le hz.1,
    mul_le_of_le_one_right hh.le hz.2.1, mul_le_of_le_one_right hh.le hz.2.2⟩

private theorem neg_box {h H : ℝ} :
    MapsTo (fun z : ℂ => -z) (Crossing.box (-h) h H) (Crossing.box (-h) h H) := by
  intro z hz
  change -h ≤ (-z).re ∧ (-z).re ≤ h ∧ |(-z).im| ≤ H
  simp only [Complex.neg_re,Complex.neg_im,abs_neg]
  exact ⟨neg_le_neg hz.2.1, (neg_le_neg hz.1).trans_eq (neg_neg _), hz.2.2⟩

private theorem budget_edge {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hbudget : ∀ᶠ q : ℝ in atTop, ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Crossing.box 0 1 1) →
      (∀ z ∈ Crossing.box 0 1 1, ‖f z‖ ≤ exp (β₀*q)) →
      (∀ j : ℕ, 0 < j → (j : ℝ) ≤ q → ‖f (((j : ℝ)*q⁻¹ : ℝ) : ℂ)‖ ≤ exp (-q)) →
      ∀ z ∈ Crossing.box (1/8) (1/8) (1/2), ‖f z‖ ≤ exp (-(2*β₀)*q))
    {ι : Type*} {V : Filter ι} {r : ι → ℝ} (hr : Tendsto r V atTop)
    {h B : ℝ} (hh : 0 < h) {F G : ι → ℂ → ℂ}
    (hF : ∀ᶠ i in V, DifferentiableOn ℂ (F i) (Crossing.box 0 h h) ∧
      ∀ z ∈ Crossing.box 0 h h, ‖F i z‖ ≤ exp ((β₀/4)*(h*r i)))
    (hG : ∀ᶠ i in V, DifferentiableOn ℂ (G i) (Crossing.box 0 h h) ∧
      ∀ z ∈ Crossing.box 0 h h, ‖G i z‖ ≤ B)
    (hgrid : ∀ᶠ i in V, ∀ j : ℕ, 0 < j → (j : ℝ) ≤ h*r i →
      ‖F i (((j : ℝ)*(r i)⁻¹ : ℝ) : ℂ) - G i (((j : ℝ)*(r i)⁻¹ : ℝ) : ℂ)‖ ≤
        exp (-h*r i)) :
    ∀ᶠ i in V, ∀ z ∈ Crossing.box (h/8) (h/8) (h/2), ‖F i z - G i z‖ ≤ exp (-(2*β₀)*(h*r i)) := by
  let q : ι → ℝ := fun i => h*r i
  have hq : Tendsto q V atTop := hr.const_mul_atTop hh
  have hβ : 0 < β₀/4 := by positivity
  have hdom : Tendsto (fun i => exp ((β₀/4)*q i)) V atTop :=
    tendsto_exp_atTop.comp (hq.const_mul_atTop hβ)
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  filter_upwards [hq.eventually hbudget, hF, hG, hgrid, hdom.eventually_ge_atTop B,
    Crossing.double_exp hq (show β₀/4 < β₀ by linarith only [hβ₀]), hr.eventually_gt_atTop 0]
    with i hi hFi hGi hgi hBi hdouble hri z hz
  let g (w : ℂ) := F i ((h : ℂ)*w) - G i ((h : ℂ)*w)
  have hmaps := scale_box hh
  have hscale : DifferentiableOn ℂ (fun w : ℂ => (h : ℂ)*w) (Crossing.box 0 1 1) :=
    ((differentiable_const (c := (h : ℂ))).mul differentiable_id).differentiableOn
  have hg : DifferentiableOn ℂ g (Crossing.box 0 1 1) :=
    (hFi.1.comp hscale hmaps).sub (hGi.1.comp hscale hmaps)
  have hb (w : ℂ) (hw : w ∈ Crossing.box 0 1 1) : ‖g w‖ ≤ exp (β₀*q i) := by
    have hf := hFi.2 _ (hmaps hw)
    have hb := (hGi.2 _ (hmaps hw)).trans hBi
    exact (norm_sub_le _ _).trans ((add_le_add hf hb).trans (by rw [← two_mul]; exact hdouble))
  have hggrid (j : ℕ) (hj : 0 < j) (hjq : (j : ℝ) ≤ q i) :
      ‖g (((j : ℝ)*(q i)⁻¹ : ℝ) : ℂ)‖ ≤ exp (-(q i)) := by
    have he : (h : ℂ) * (((j : ℝ)*(q i)⁻¹ : ℝ) : ℂ) = (((j : ℝ)*(r i)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      dsimp only [q]
      field_simp
    have hn : -(q i) = -h*r i := by simp only [q,neg_mul]
    simpa only [g,he,hn] using hgi j hj hjq
  let w : ℂ := (↑(h⁻¹) : ℂ)*z
  have hw : w ∈ Crossing.box (1/8) (1/8) (1/2) := by
    change 1/8 ≤ ((↑(h⁻¹) : ℂ)*z).re ∧ ((↑(h⁻¹) : ℂ)*z).re ≤ 1/8 ∧
      |((↑(h⁻¹) : ℂ)*z).im| ≤ 1/2
    rw [scale_re,scale_im,abs_mul,abs_of_pos (inv_pos.mpr hh)]
    have he : z.re = h/8 := le_antisymm hz.2.1 hz.1
    have ha : h⁻¹*(h/8) = 1/8 := by rw [← mul_div_assoc,inv_mul_cancel₀ hh.ne']
    have hb : h⁻¹*(h/2) = 1/2 := by rw [← mul_div_assoc,inv_mul_cancel₀ hh.ne']
    rw [he,ha]
    exact ⟨le_rfl,le_rfl,(mul_le_mul_of_nonneg_left hz.2.2 (inv_nonneg.mpr hh.le)).trans_eq hb⟩
  have hcancel : (h : ℂ)*w = z := by
    rw [show w = (h : ℂ)⁻¹*z by simp only [w,Complex.ofReal_inv], ← mul_assoc,
      mul_inv_cancel₀ hc,one_mul]
  simpa only [g,hcancel,q] using hi g hg hb hggrid w hw

/-- A single exponential budget, measured relative to the size of the square,
suffices to pass both orderings across the real-time axis. -/
theorem passage_of_budget :
    ∃ β : ℝ, 0 < β ∧ ∀ {ι : Type*} {V : Filter ι} {r : ι → ℝ}, Tendsto r V atTop →
      ∀ {s u h B : ℝ}, 0 < h → h ≤ s → |u| < h/8 → 1 ≤ B → ∀ {F G J : ι → ℂ → ℂ},
        (∀ᶠ i in V, DifferentiableOn ℂ (F i) (Crossing.box (-h) h h) ∧
          ∀ z ∈ Crossing.box (-h) h h, ‖F i z‖ ≤ exp (β*h*r i)) →
        (∀ᶠ i in V, DifferentiableOn ℂ (G i) (Crossing.box 0 h h) ∧
          ∀ z ∈ Crossing.box 0 h h, ‖G i z‖ ≤ B) →
        (∀ᶠ i in V, DifferentiableOn ℂ (J i) (Crossing.box 0 h h) ∧
          ∀ z ∈ Crossing.box 0 h h, ‖J i z‖ ≤ B) →
        (∀ᶠ i in V, ∀ j : ℕ, 0 < j → (j : ℝ) ≤ h*r i →
          ‖F i (((j : ℝ)*(r i)⁻¹ : ℝ) : ℂ) - G i (((j : ℝ)*(r i)⁻¹ : ℝ) : ℂ)‖ ≤
            exp (-h*r i)) →
        (∀ᶠ i in V, ∀ j : ℕ, 0 < j → (j : ℝ) ≤ h*r i →
          ‖F i (-(((j : ℝ)*(r i)⁻¹ : ℝ) : ℂ)) - J i (((j : ℝ)*(r i)⁻¹ : ℝ) : ℂ)‖ ≤
            exp (-h*r i)) →
        Passage V s u G J := by
  obtain ⟨β₀,hβ₀,hbudget⟩ := edge_budget
  let β := β₀/4
  refine ⟨β,by positivity,?_⟩
  intro ι V r hr s u h B hh hhs hu hB F G J hF hG hJ hg hj
  let d := h/8
  let H := h/2
  let q (i : ι) := h*r i
  have hq : Tendsto q V atTop := hr.const_mul_atTop hh
  have hd : 0 < d := by positivity
  have hd₂ : 0 < d^2 := by positivity
  have hdh : d ≤ h := by dsimp only [d]; linarith only [hh]
  have hHh : H ≤ h := by dsimp only [H]; linarith only [hh]
  have hheight : |u|+3*d ≤ H := by dsimp only [d,H]; linarith only [hu]
  have hwidth : 2*d ≤ H := by dsimp only [d,H]; linarith only [hh]
  have hpart : Crossing.box 0 h h ⊆ Crossing.box (-h) h h := fun _ hz =>
    ⟨(neg_nonpos.mpr hh.le).trans hz.1,hz.2⟩
  have hpart' : Crossing.box (-d) d H ⊆ Crossing.box (-h) h h := fun _ hz =>
    ⟨(neg_le_neg hdh).trans hz.1,hz.2.1.trans hdh,hz.2.2.trans hHh⟩
  have hhalf : Crossing.box 0 d H ⊆ Crossing.box 0 h h := fun _ hz =>
    ⟨hz.1,hz.2.1.trans hdh,hz.2.2.trans hHh⟩
  have hdiffneg {a b c : ℝ} : DifferentiableOn ℂ (fun z : ℂ => -z) (Crossing.box a b c) :=
    differentiable_id.neg.differentiableOn
  have hFplus : ∀ᶠ i in V, DifferentiableOn ℂ (F i) (Crossing.box 0 h h) ∧
      ∀ z ∈ Crossing.box 0 h h, ‖F i z‖ ≤ exp ((β₀/4)*(h*r i)) :=
    hF.mono fun i hi => ⟨hi.1.mono hpart,fun z hz => by
      simpa only [β,mul_assoc] using hi.2 z (hpart hz)⟩
  have hFminus : ∀ᶠ i in V, DifferentiableOn ℂ (fun z => F i (-z)) (Crossing.box 0 h h) ∧
      ∀ z ∈ Crossing.box 0 h h, ‖F i (-z)‖ ≤ exp ((β₀/4)*(h*r i)) := by
    have hm : MapsTo (fun z : ℂ => -z) (Crossing.box 0 h h) (Crossing.box (-h) h h) :=
      fun _ hz => neg_box (hpart hz)
    exact hF.mono fun i hi => ⟨hi.1.comp hdiffneg hm,fun z hz => by
      simpa only [β,mul_assoc] using hi.2 (-z) (hm hz)⟩
  have heG := budget_edge hβ₀ hbudget hr hh hFplus hG hg
  have heJ := budget_edge hβ₀ hbudget hr hh hFminus hJ hj
  let A (i : ι) := β₀ / d^2 * q i
  have hA : Tendsto A V atTop := hq.const_mul_atTop (div_pos hβ₀ hd₂)
  have hAeq (i : ι) : A i * d^2 = β₀ * q i := by
    calc
      A i * d^2 = (β₀ / d^2 * d^2) * q i := by dsimp only [A]; ring
      _ = _ := by rw [div_mul_cancel₀ _ hd₂.ne']
  have hAedge (i : ι) : -(2*A i*d^2) = -(2*β₀)*(h*r i) := by
    rw [show 2*A i*d^2 = 2*(A i*d^2) by ring, hAeq]
    dsimp only [q]
    ring
  refine ⟨A,B,d,H,hA,hd,hdh.trans hhs,hheight,?_⟩
  filter_upwards [hF,hG,hJ,heG,heJ,hA.eventually_gt_atTop 0,
    (hq.const_mul_atTop hβ₀).eventually_ge_atTop 1,hq.eventually_ge_atTop 0]
    with i hFi hGi hJi heGi heJi hAi hAi₀ hqi
  have hAi' : 1 ≤ A i*d^2 := (hAeq i).symm ▸ hAi₀
  have hgrowth (z : ℂ) (hz : z ∈ Crossing.box (-d) d H) : ‖F i z‖ ≤ B*exp (A i*d^2) := by
    rw [hAeq]
    have hβle : β ≤ β₀ := by dsimp only [β]; linarith only [hβ₀]
    have h' : β*h*r i ≤ β₀*q i := by
      simpa only [q,mul_assoc] using mul_le_mul_of_nonneg_right hβle hqi
    exact ((hFi.2 z (hpart' hz)).trans (exp_le_exp.mpr h')).trans
      (le_mul_of_one_le_left (exp_pos _).le hB)
  have hmatch {f g : ℂ → ℂ}
      (hf : DifferentiableOn ℂ f (Crossing.box (-d) d H))
      (hfb : ∀ z ∈ Crossing.box (-d) d H, ‖f z‖ ≤ B*exp (A i*d^2))
      (hg : DifferentiableOn ℂ g (Crossing.box 0 h h) ∧ ∀ z ∈ Crossing.box 0 h h, ‖g z‖ ≤ B)
      (he : ∀ z ∈ Crossing.box d d H, ‖f z - g z‖ ≤ exp (-(2*β₀)*(h*r i))) :
      Match (A i) B d H f g := by
    refine ⟨hAi,zero_le_one.trans hB,hd,hwidth,hAi',hf.continuousOn,
      hf.mono (core_subset _ _ _),hfb,(hg.1.mono hhalf).continuousOn,
      hg.1.mono ((core_subset _ _ _).trans hhalf),fun z hz => hg.2 z (hhalf hz),?_⟩
    intro z hz hzd
    rw [hAedge]
    exact (he z ⟨hzd.ge,hz.2⟩).trans (le_mul_of_one_le_left (exp_pos _).le hB)
  have hf := hFi.1.mono hpart'
  exact ⟨F i,hmatch hf hgrowth hGi heGi,
    hmatch (hf.comp hdiffneg neg_box) (fun z hz => hgrowth (-z) (neg_box hz)) hJi heJi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
