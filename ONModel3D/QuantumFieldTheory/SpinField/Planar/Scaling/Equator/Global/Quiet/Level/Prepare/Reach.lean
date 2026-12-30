module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Vectors linked by a group at an imaginary time. A bounded holomorphic
vector function on a strip has the orbit of the first vector on the lower
edge and the orbit of the second one on the upper edge. The three lines
theorem bounds all vectors in between. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Complex Filter Set
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open scoped Topology InnerProductSpace ComplexConjugate

section Line

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] {f g : ℂ → B} {θ a b : ℝ}

/-- The three lines theorem on a horizontal strip. -/
theorem three_lines (hθ : 0 < θ) (hd : DifferentiableOn ℂ f {z | 0 < z.im ∧ z.im < θ})
    (hc : ContinuousOn f {z | 0 ≤ z.im ∧ z.im ≤ θ})
    (hb : ∃ C, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ θ → ‖f z‖ ≤ C)
    (h₀ : ∀ t : ℝ, ‖f t‖ ≤ a) (h₁ : ∀ t : ℝ, ‖f (t + θ * I)‖ ≤ b)
    {z : ℂ} (hz : 0 ≤ z.im) (hz' : z.im ≤ θ) :
    ‖f z‖ ≤ a ^ (1 - z.im/θ) * b ^ (z.im/θ) := by
  let q (w : ℂ) : ℂ := θ * w * I
  have hq : Differentiable ℂ q := by
    dsimp only [q]
    fun_prop
  have him (w : ℂ) : (q w).im = θ * w.re := by simp [q]
  have hre (w : ℂ) : (q w).re = -(θ * w.im) := by simp [q]
  have hcl : closure (verticalStrip 0 1) ⊆ verticalClosedStrip 0 1 :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_re)
  have hm {w : ℂ} (hw : w ∈ verticalClosedStrip 0 1) : 0 ≤ (q w).im ∧ (q w).im ≤ θ := by
    rw [him]
    exact ⟨mul_nonneg hθ.le hw.1,mul_le_of_le_one_right hθ.le hw.2⟩
  have hdc : DiffContOnCl ℂ (f ∘ q) (verticalStrip 0 1) := by
    refine ⟨hd.comp hq.differentiableOn fun w hw => ?_,
      (hc.comp hq.continuous.continuousOn fun w hw => hm hw).mono hcl⟩
    change 0 < (q w).im ∧ (q w).im < θ
    rw [him]
    exact ⟨mul_pos hθ hw.1,mul_lt_of_lt_one_right hθ hw.2⟩
  obtain ⟨C,hC⟩ := hb
  have hB : BddAbove ((norm ∘ (f ∘ q)) '' verticalClosedStrip 0 1) := by
    refine ⟨C,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hC _ (hm hw).1 (hm hw).2
  let w : ℂ := -(I * z) / θ
  have hw : q w = z := by
    have hθ' : (θ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hθ.ne'
    dsimp only [q,w]
    rw [mul_div_cancel₀ _ hθ']
    linear_combination (-z) * I_mul_I
  have hwr : w.re = z.im/θ := by
    have h := congrArg Complex.im hw
    rw [him] at h
    rw [← h, mul_div_cancel_left₀ _ hθ.ne']
  have hmem : w ∈ verticalClosedStrip 0 1 := by
    change 0 ≤ w.re ∧ w.re ≤ 1
    rw [hwr]
    exact ⟨div_nonneg hz hθ.le,(div_le_one hθ).mpr hz'⟩
  have h := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' (f ∘ q)
    (a := a) (b := b) hmem hdc hB (fun u hu => ?_) fun u hu => ?_
  · rwa [Function.comp_apply, hw, hwr] at h
  · have he : q u = ((-(θ * u.im) : ℝ) : ℂ) :=
      Complex.ext (by rw [hre, ofReal_re]) (by rw [him, ofReal_im, show u.re = 0 from hu, mul_zero])
    rw [Function.comp_apply, he]
    exact h₀ _
  · have he : q u = ((-(θ * u.im) : ℝ) : ℂ) + θ * I := by
      refine Complex.ext ?_ ?_
      · rw [hre]
        simp
      · rw [him, show u.re = 1 from hu]
        simp
    rw [Function.comp_apply, he]
    exact h₁ _

/-- A strip function is determined by its lower edge. -/
theorem strip_agree (hθ : 0 < θ) (hd : DifferentiableOn ℂ f {z | 0 < z.im ∧ z.im < θ})
    (hc : ContinuousOn f {z | 0 ≤ z.im ∧ z.im ≤ θ})
    (hb : ∃ C, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ θ → ‖f z‖ ≤ C)
    (hd' : DifferentiableOn ℂ g {z | 0 < z.im ∧ z.im < θ})
    (hc' : ContinuousOn g {z | 0 ≤ z.im ∧ z.im ≤ θ})
    (hb' : ∃ C, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ θ → ‖g z‖ ≤ C)
    (h : ∀ t : ℝ, f t = g t) {z : ℂ} (hz : 0 ≤ z.im) (hz' : z.im ≤ θ) : f z = g z := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨D,hD⟩ := hb'
  have hB (z : ℂ) (h₀ : 0 ≤ z.im) (h₁ : z.im ≤ θ) : ‖(f - g) z‖ ≤ C + D :=
    (norm_sub_le _ _).trans (add_le_add (hC z h₀ h₁) (hD z h₀ h₁))
  have ho {w : ℂ} (h₀ : 0 ≤ w.im) (h₁ : w.im < θ) : f w = g w := by
    have hn := three_lines (a := 0) (b := C+D) hθ (hd.sub hd') (hc.sub hc') ⟨C+D,hB⟩
      (fun t => by rw [Pi.sub_apply, h, sub_self, norm_zero]) (fun t => hB _ (by simp [hθ.le]) (by simp))
      h₀ h₁.le
    rw [Real.zero_rpow (sub_pos.mpr ((div_lt_one hθ).mpr h₁)).ne', zero_mul] at hn
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)
  rcases hz'.lt_or_eq with hl | he
  · exact ho hz hl
  let q (s : ℝ) : ℂ := z.re + s * I
  have hq : Continuous q := by
    dsimp only [q]
    fun_prop
  have hi (s : ℝ) : (q s).im = s := by simp [q]
  have hm : MapsTo q (Icc 0 θ) {z | 0 ≤ z.im ∧ z.im ≤ θ} := fun s hs => by
    change 0 ≤ (q s).im ∧ (q s).im ≤ θ
    rwa [hi]
  have hE : EqOn (f ∘ q) (g ∘ q) (Ico 0 θ) := fun s hs => ho (by rw [hi]; exact hs.1)
    (by rw [hi]; exact hs.2)
  have hz₀ : q θ = z := Complex.ext (by simp [q]) (by rw [hi, he])
  have hf := hE.of_subset_closure (hc.comp hq.continuousOn hm) (hc'.comp hq.continuousOn hm)
    Ico_subset_Icc_self (by rw [closure_Ico hθ.ne]) (right_mem_Icc.mpr hθ.le)
  rwa [Function.comp_apply, Function.comp_apply, hz₀] at hf

end Line

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {θ τ σ : ℝ} {v w x y z : H}

/-- The vector w is the value at the imaginary time θ of the orbit of v. -/
def Reach (U : ℝ → H → H) (v w : H) (θ : ℝ) : Prop :=
  ∃ F : ℂ → H, DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < θ} ∧
    ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ θ} ∧
    (∃ C, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ θ → ‖F z‖ ≤ C) ∧
    (∀ t : ℝ, F t = U t v) ∧ ∀ t : ℝ, F (t + θ * I) = U t w

namespace Reach

variable {U : ℝ → H →ₗᵢ[ℂ] H}

theorem sub (h : Reach (fun t => U t) v w θ) (h' : Reach (fun t => U t) x y θ) :
    Reach (fun t => U t) (v - x) (w - y) θ := by
  obtain ⟨F,hd,hc,⟨C,hC⟩,h₀,h₁⟩ := h
  obtain ⟨G,hd',hc',⟨D,hD⟩,h₀',h₁'⟩ := h'
  refine ⟨F-G,hd.sub hd',hc.sub hc',⟨C+D,fun z hz hz' =>
    (norm_sub_le _ _).trans (add_le_add (hC z hz hz') (hD z hz hz'))⟩,fun t => ?_,fun t => ?_⟩
  · exact (congrArg₂ (· - ·) (h₀ t) (h₀' t)).trans (map_sub (U t) v x).symm
  · exact (congrArg₂ (· - ·) (h₁ t) (h₁' t)).trans (map_sub (U t) w y).symm

/-- The strip function of a longer time passes through the vectors reached before. -/
theorem value {F : ℂ → H} (hd : DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < τ})
    (hc : ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ τ})
    (hb : ∃ C, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ τ → ‖F z‖ ≤ C) (h₀ : ∀ t : ℝ, F t = U t x)
    (h : Reach (fun t => U t) x z σ) (hσ : 0 < σ) (hτ : σ ≤ τ) (t : ℝ) :
    F (t + σ * I) = U t z := by
  obtain ⟨G,hd',hc',hb',h₀',h₁'⟩ := h
  obtain ⟨C,hC⟩ := hb
  refine Eq.trans ?_ (h₁' t)
  exact strip_agree hσ (hd.mono fun z hz => ⟨hz.1,hz.2.trans_le hτ⟩)
    (hc.mono fun z hz => ⟨hz.1,hz.2.trans hτ⟩) ⟨C,fun z hz hz' => hC z hz (hz'.trans hτ)⟩
    hd' hc' hb' (fun t => (h₀ t).trans (h₀' t).symm) (by simp [hσ.le]) (by simp)

/-- A linear reading of a vector in the middle is bounded by its readings
of the orbits of the two end vectors. -/
theorem interpolate {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] (L : H →L[ℂ] B)
    (hU : U 0 z = z) (h : Reach (fun t => U t) x y τ) (h' : Reach (fun t => U t) x z σ)
    (hσ : 0 < σ) (hτ : σ ≤ τ) {a b : ℝ} (ha : ∀ t, ‖L (U t x)‖ ≤ a) (hb : ∀ t, ‖L (U t y)‖ ≤ b) :
    ‖L z‖ ≤ a ^ (1 - σ/τ) * b ^ (σ/τ) := by
  obtain ⟨F,hd,hc,⟨C,hC⟩,h₀,h₁⟩ := h
  have hv := value hd hc ⟨C,hC⟩ h₀ h' hσ hτ 0
  rw [ofReal_zero, zero_add, hU] at hv
  have hi : ((σ : ℂ) * I).im = σ := by simp
  have ht := three_lines (f := fun z => L (F z)) (hσ.trans_le hτ)
    (L.differentiable.comp_differentiableOn hd) (L.continuous.comp_continuousOn hc)
    ⟨‖L‖ * C,fun z hz hz' => (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC z hz hz') (norm_nonneg _))⟩
    (fun t => by rw [h₀]; exact ha t) (fun t => by rw [h₁]; exact hb t)
    (z := σ * I) (by rw [hi]; exact hσ.le) (by rw [hi]; exact hτ)
  rwa [hv, hi] at ht

/-- The norm in the middle. -/
theorem norm_le (hU : U 0 z = z) (h : Reach (fun t => U t) x y τ) (h' : Reach (fun t => U t) x z σ)
    (hσ : 0 < σ) (hτ : σ ≤ τ) {a b : ℝ} (ha : ‖x‖ ≤ a) (hb : ‖y‖ ≤ b) :
    ‖z‖ ≤ a ^ (1 - σ/τ) * b ^ (σ/τ) :=
  h.interpolate (ContinuousLinearMap.id ℂ H) hU h' hσ hτ
    (fun t => ((U t).norm_map x).trans_le ha) fun t => ((U t).norm_map y).trans_le hb

/-- Convergence of the first vectors gives convergence at every smaller
time, if the vectors at the larger time stay bounded. -/
theorem tendsto {X Y Z : ℕ → H} {C : ℝ} (hU : ∀ x, U 0 x = x)
    (hx : Tendsto X atTop (𝓝 x)) (h : ∀ n, Reach (fun t => U t) (X n) (Y n) τ)
    (h₀ : Reach (fun t => U t) x y τ) (hY : ∀ n, ‖Y n‖ ≤ C)
    (h' : ∀ n, Reach (fun t => U t) (X n) (Z n) σ) (h₀' : Reach (fun t => U t) x z σ)
    (hσ : 0 < σ) (hτ : σ < τ) : Tendsto Z atTop (𝓝 z) := by
  have hs : 0 < 1 - σ/τ := sub_pos.mpr ((div_lt_one (hσ.trans hτ)).mpr hτ)
  have hb (n : ℕ) : ‖Z n - z‖ ≤ ‖X n - x‖ ^ (1 - σ/τ) * (C + ‖y‖) ^ (σ/τ) :=
    norm_le (hU _) ((h n).sub h₀) ((h' n).sub h₀') hσ hτ.le le_rfl
      ((norm_sub_le _ _).trans (add_le_add_left (hY n) _))
  have hl : Tendsto (fun n => ‖X n - x‖ ^ (1 - σ/τ) * (C + ‖y‖) ^ (σ/τ)) atTop (𝓝 0) := by
    have h := ((tendsto_iff_norm_sub_tendsto_zero.mp hx).rpow_const (.inr hs.le)).mul_const
      ((C + ‖y‖) ^ (σ/τ))
    rwa [Real.zero_rpow hs.ne', zero_mul] at h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hb hl)

/-- The operator of an imaginary time is symmetric. -/
theorem symmetric (hθ : 0 < θ) (h : Reach (fun t => U t) v w θ)
    (h' : Reach (fun t => U t) x y θ) : ⟪w,x⟫_ℂ = ⟪v,y⟫_ℂ := by
  obtain ⟨F,hd,hc,⟨C,hC⟩,h₀,h₁⟩ := h
  obtain ⟨G,hd',hc',⟨D,hD⟩,h₀',h₁'⟩ := h'
  let q (z : ℂ) : ℂ := z + θ * I
  let k (z : ℂ) : ℂ := ⟪F (q (conj z)),G z⟫_ℂ
  have hi (z : ℂ) : (q (conj z)).im = θ - z.im := by
    simp [q]
    ring
  have hq : Continuous fun z => q (conj z) := by
    dsimp only [q]
    fun_prop
  have hm : MapsTo (fun z => q (conj z)) {z | 0 ≤ z.im ∧ z.im ≤ θ} {z | 0 ≤ z.im ∧ z.im ≤ θ} :=
    fun z hz => by
      change 0 ≤ (q (conj z)).im ∧ (q (conj z)).im ≤ θ
      rw [hi]
      exact ⟨sub_nonneg.mpr hz.2,sub_le_self _ hz.1⟩
  have hkd : DifferentiableOn ℂ k {z | 0 < z.im ∧ z.im < θ} := fun z hz => by
    have ho : IsOpen {z : ℂ | 0 < z.im ∧ z.im < θ} :=
      (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
    have hw : q (conj z) ∈ {z : ℂ | 0 < z.im ∧ z.im < θ} := by
      change 0 < (q (conj z)).im ∧ (q (conj z)).im < θ
      rw [hi]
      exact ⟨sub_pos.mpr hz.2,sub_lt_self _ hz.1⟩
    have hF : DifferentiableAt ℂ (fun u => F (q u)) (conj z) :=
      (hd.differentiableAt (ho.mem_nhds hw)).comp _ (differentiableAt_id.add_const _)
    have h : DifferentiableAt ℂ (fun u => innerSL ℂ (F (q (conj u)))) z :=
      hF.comp_semilinear₂ (innerSL ℂ) (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap
    exact (h.clm_apply (hd'.differentiableAt (ho.mem_nhds hz))).differentiableWithinAt
  have hkc : ContinuousOn k {z | 0 ≤ z.im ∧ z.im ≤ θ} := (hc.comp hq.continuousOn hm).inner hc'
  have hkb : ∃ C, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ θ → ‖k z‖ ≤ C := by
    refine ⟨C * D,fun z hz hz' => (norm_inner_le_norm _ _).trans ?_⟩
    have hn := hm ⟨hz,hz'⟩
    exact mul_le_mul (hC _ hn.1 hn.2) (hD z hz hz') (norm_nonneg _)
      ((norm_nonneg _).trans (hC _ hn.1 hn.2))
  have hl (t : ℝ) : k t = ⟪w,x⟫_ℂ := by
    change ⟪F (conj (t:ℂ) + θ * I),G t⟫_ℂ = _
    rw [conj_ofReal, h₁, h₀', LinearIsometry.inner_map_map]
  have he := strip_agree hθ hkd hkc hkb (differentiableOn_const ⟪w,x⟫_ℂ) continuousOn_const
    ⟨_,fun _ _ _ => le_rfl⟩ hl (z := θ * I) (by simp [hθ.le]) (by simp)
  rw [← he]
  change ⟪F (conj ((θ:ℂ) * I) + θ * I),G (θ * I)⟫_ℂ = _
  have hz : conj ((θ:ℂ) * I) + θ * I = ((0:ℝ):ℂ) := by simp
  have hx := h₀ 0
  have hy := h₁' 0
  rw [ofReal_zero, zero_add] at hy
  rw [hz, hx, hy]
  exact LinearIsometry.inner_map_map _ _ _

end Reach
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
