module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Growth

/-! Radii at which the arms and the crossed marks are doubling. At these radii the crossed mass in a large ball is bounded by the arms in the small ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Metric
open scoped ENNReal Topology

variable {F : Field} {t r s η : ℝ} {K : Set (Point 2)}

namespace Frame
variable (S : Frame F K t)
include S

/-- The arms and the crossed marks have at least the mass of a bounded density. -/
theorem lower : ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
    ENNReal.ofReal (c*r^3) ≤ armBall F K t r ∧ ENNReal.ofReal (c*r^3) ≤ crossBall F K t r := by
  have h := S.law
  have ht := h.pos
  have h₀ : ‖(0 : Point 2)‖ < t := by rw [norm_zero]; exact ht
  have half : (1/2:ℝ) ≤ 1 := by norm_num
  obtain ⟨δ,hδ,hb⟩ := S.near.blow _ (S.leg half) S.full 1
  let J := F.J (tower K t (1/2)) (tower K t (1/2)) 0
  let A := F.A (tower K t 1) 0
  have hJ : 0 < J := S.full
  have hA : 0 < A := h.positive_A _ 0 (S.leg le_rfl) (S.nonzero half) h₀
  have vol (r : ℝ) (hr : 0 < r) : volume (closedBall (fun _ => 3*r/8 : Point 2) (r/8)) =
      ENNReal.ofReal ((r/4)^3) := by
    rw [Real.volume_pi_closedBall _ (by positivity)]
    norm_num
    congr 1
    ring
  have place (r : ℝ) (hr : 0 < r) (y : Point 2) (hy : y ∈ closedBall (fun _ => 3*r/8 : Point 2) (r/8)) :
      r/4 ≤ ‖y‖ ∧ ‖y‖ ≤ r/2 := by
    have h₁ := mem_closedBall_iff_norm.mp hy
    have h₂ : ‖(fun _ => 3*r/8 : Point 2)‖ = 3*r/8 := by
      rw [pi_norm_const,Real.norm_of_nonneg (by positivity)]
    have h₃ := norm_sub_norm_le y (fun _ => 3*r/8 : Point 2)
    have h₄ := norm_sub_norm_le (fun _ => 3*r/8 : Point 2) y
    rw [norm_sub_rev] at h₄
    rw [h₂] at h₃ h₄
    exact ⟨by linarith only [h₁,h₄],by linarith only [h₁,h₃]⟩
  have hw (r : ℝ) (hr : 0 < r) (hr' : r ≤ δ) (s : ℝ) (hs : 1/2 ≤ s) (hs' : s ≤ 1) (y : Point 2)
      (hy : y ∈ closedBall (fun _ => 3*r/8 : Point 2) (r/8)) : 1 ≤ F.w (tower K t s) 0 y := by
    obtain ⟨p₁,p₂⟩ := place r hr y hy
    refine (hb y (norm_pos_iff.mp (by linarith only [p₁,hr])) (by linarith only [p₂,hr',hr])).trans ?_
    exact (h.linear_w 0 y).mono (S.leg half) (S.leg hs') (tower_mono hs)
  refine ⟨min (1/64) (J/(2*A)/64),min δ (t/4),by positivity,by positivity,fun r hr hr' => ?_⟩
  have r₁ := hr'.trans (min_le_left ..)
  have r₂ := hr'.trans (min_le_right ..)
  have hs₀ : 0 ≤ r/t := by positivity
  have hs₁ : r/t ≤ 1/4 := (div_le_iff₀ ht).mpr (by linarith only [r₂])
  constructor
  · calc _ ≤ ENNReal.ofReal ((r/4)^3) := ENNReal.ofReal_le_ofReal (by
          have := mul_le_mul_of_nonneg_right (min_le_left (1/64) (J/(2*A)/64)) (by positivity : 0 ≤ r^3)
          linarith only [this])
      _ = ∫⁻ _ in closedBall (fun _ => 3*r/8 : Point 2) (r/8), 1 := by rw [setLIntegral_one,vol r hr]
      _ ≤ ∫⁻ y in closedBall (fun _ => 3*r/8 : Point 2) (r/8), ENNReal.ofReal (F.w (tower K t 1) 0 y) :=
        setLIntegral_mono' measurableSet_closedBall fun y hy =>
          ENNReal.one_le_ofReal.mpr (hw r hr r₁ 1 half le_rfl y hy)
      _ ≤ _ := lintegral_mono_set fun y hy => mem_closedBall_zero_iff.mpr (by
        linarith only [(place r hr y hy).2,hr])
  · let b := tower K t (1/2+r/t)
    let ψ := plateau (r/4) (r/2)
    have hb' : Leg t b := S.leg (by linarith only [hs₁])
    have hψ : Mark t 0 ψ := plateau_mark (by positivity) (by positivity) (by linarith only [r₂,hr,ht])
    obtain ⟨f₁,f₂,_,f₄⟩ := h.form b b 0 ψ hb' hb' h₀ hψ
    set m := (mass ψ (F.w b 0)).toReal
    set N := (mass ψ (F.n b b 0)).toReal
    have hm : (r/4)^3 ≤ m := by
      refine (ENNReal.ofReal_le_iff_le_toReal f₁).mp ?_
      rw [← vol r hr,← setLIntegral_one,← lintegral_indicator measurableSet_closedBall]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ closedBall (fun _ => 3*r/8 : Point 2) (r/8)
      · obtain ⟨p₁,p₂⟩ := place r hr y hy
        rw [indicator_of_mem hy,show ψ y = 1 from plateau_one (by positivity) (by positivity) p₁ p₂,
          ENNReal.ofReal_one,one_mul]
        exact ENNReal.one_le_ofReal.mpr (hw r hr r₁ _ (by linarith only [hs₀]) (by linarith only [hs₁]) y hy)
      · rw [indicator_of_notMem hy]; exact zero_le
    have hm₀ : 0 < m := (by positivity : 0 < (r/4)^3).trans_le hm
    have hA' : F.A b 0 ≤ A := (h.linear_A 0).mono hb' (S.leg le_rfl) (tower_mono (by linarith only [hs₁]))
    have hbb : tower K t (1/2) ≤ b := tower_mono (by linarith only [hs₀])
    have hJ' : J ≤ F.J b b 0 := by
      refine ((h.linear_J _ 0 (S.leg half)).mono (S.leg half) hb' hbb).trans ?_
      rw [h.symm_J]
      exact (h.linear_J b 0 hb').mono (S.leg half) hb' hbb
    have hN₀ : 0 ≤ N := ENNReal.toReal_nonneg
    have hAb := (h.linear_A 0).nonneg b hb'
    have hN : J/(2*A)*m ≤ N := by
      have k₁ : F.J b b 0*m ≤ 2*F.A b 0*N := by
        refine le_of_mul_le_mul_right ?_ hm₀
        have : 0 ≤ F.A b 0^2*(double ψ ψ (F.s b b 0)).toReal := by positivity
        linarith only [f₄,this]
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      have k₂ := mul_le_mul_of_nonneg_right hJ' hm₀.le
      have k₃ := mul_le_mul_of_nonneg_right hA' hN₀
      linarith only [k₁,k₂,k₃]
    have hball : mass ψ (F.n b b 0) ≤ crossBall F K t r := mass_ball (fun y hy => ⟨plateau_le y,
      (plateau_support (by positivity) (by positivity) hy).2.trans_eq (by ring)⟩) _
    refine le_trans ?_ hball
    refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_toReal f₂).le
    have k₁ := mul_le_mul_of_nonneg_right (min_le_right (1/64) (J/(2*A)/64)) (by positivity : 0 ≤ r^3)
    have k₂ := mul_le_mul_of_nonneg_left hm (show 0 ≤ J/(2*A) by positivity)
    linarith only [k₁,k₂,hN]

/-- Arbitrarily small radii with a common bound for both masses in a larger ball. -/
theorem radii : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ 0 < (armBall F K t r).toReal ∧
    armBall F K t (16*r) ≤ ENNReal.ofReal (C*(armBall F K t r).toReal) ∧
      crossBall F K t (16*r) ≤ ENNReal.ofReal (C*(armBall F K t r).toReal) := by
  have ht := S.law.pos
  obtain ⟨c,δ,hc,hδ,hlow⟩ := S.lower
  obtain ⟨δ₁,hδ₁,hfin⟩ := S.near.finite _ (S.leg le_rfl)
  obtain ⟨M,hM,hsq⟩ := S.square
  let r₀ := min (min δ δ₁) (t/2)
  have hr₀ : 0 < r₀ := by positivity
  have d₁ : r₀ ≤ δ := (min_le_left ..).trans (min_le_left ..)
  have d₂ : r₀ ≤ δ₁ := (min_le_left ..).trans (min_le_right ..)
  have d₃ : r₀ ≤ t/2 := min_le_right ..
  have hE (r : ℝ) (hr : r ≤ r₀) : armBall F K t r ≠ ⊤ :=
    ne_top_of_le_ne_top hfin.arm (lintegral_mono_set (closedBall_subset_closedBall (hr.trans d₂)))
  have hF (r : ℝ) (hr : r ≤ r₀) : crossBall F K t r ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin.cross ((lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_).trans
      (lintegral_mono_set (closedBall_subset_closedBall (hr.trans d₂))))
    have hs : 1/2+r/t ≤ 1 := by
      have := (div_le_iff₀ ht).mpr ((hr.trans d₃).trans_eq (by ring) : r ≤ 1/2*t)
      linarith only [this]
    exact (S.law.n_le (S.leg hs) (S.leg le_rfl) zero_le_one (by rw [one_smul]; exact tower_mono hs) 0 y).trans_eq
      (by ring)
  refine ⟨16^7*max 1 (M*16^7*16^7),by positivity,fun ε hε => ?_⟩
  obtain ⟨r,hr,hrε,hr₁,h₁,h₂⟩ := select (e := fun r => (armBall F K t r).toReal)
    (f := fun r => (crossBall F K t r).toReal) hc hr₀
    (fun r s _ hrs hs => ENNReal.toReal_mono (hE s hs) (armBall_mono hrs))
    (fun r s _ hrs hs => ENNReal.toReal_mono (hF s hs) (S.crossBall_mono hrs (hs.trans d₃)))
    (fun r hr hr' => (ENNReal.ofReal_le_iff_le_toReal (hE r hr')).mp (hlow r hr (hr'.trans d₁)).1)
    (fun r hr hr' => (ENNReal.ofReal_le_iff_le_toReal (hF r hr')).mp (hlow r hr (hr'.trans d₁)).2) hε
  have r₁ : r ≤ r₀ := by linarith only [hr₁,hr]
  have r₄ : 4*r ≤ r₀ := by linarith only [hr₁,hr]
  set e := (armBall F K t r).toReal
  set f := (crossBall F K t r).toReal
  have he : 0 < e := (by positivity : 0 < c*r^3).trans_le
    ((ENNReal.ofReal_le_iff_le_toReal (hE r r₁)).mp (hlow r hr (r₁.trans d₁)).1)
  have hf : 0 < f := (by positivity : 0 < c*r^3).trans_le
    ((ENNReal.ofReal_le_iff_le_toReal (hF r r₁)).mp (hlow r hr (r₁.trans d₁)).2)
  have k₁ := hsq r hr (by linarith only [hr₁,hr,d₃]) (hE _ r₄) (hF _ r₄)
  have k₂ := (ENNReal.toReal_mono (hE _ hr₁) (armBall_mono (F := F) (K := K) (t := t)
    (show 4*r ≤ 16*r by linarith only [hr]))).trans h₁
  have k₃ := (ENNReal.toReal_mono (hF _ hr₁) (S.crossBall_mono (show 4*r ≤ 16*r by linarith only [hr])
    (hr₁.trans d₃))).trans h₂
  have k₄ : f ≤ M*16^7*16^7*e := by
    refine le_of_mul_le_mul_right ?_ hf
    have := mul_le_mul_of_nonneg_left (mul_le_mul k₂ k₃ ENNReal.toReal_nonneg (by positivity)) hM
    calc f*f = f^2 := (sq f).symm
      _ ≤ _ := k₁.trans this
      _ = _ := by ring
  refine ⟨r,hr,hrε,he,?_,?_⟩
  · rw [← ENNReal.ofReal_toReal (hE _ hr₁)]
    refine ENNReal.ofReal_le_ofReal (h₁.trans ?_)
    have := mul_le_mul_of_nonneg_right (le_max_left 1 (M*16^7*16^7)) he.le
    linarith only [this]
  · rw [← ENNReal.ofReal_toReal (hF _ hr₁)]
    refine ENNReal.ofReal_le_ofReal (h₂.trans ?_)
    have := mul_le_mul_of_nonneg_right (le_max_right 1 (M*16^7*16^7)) he.le
    linarith only [this,k₄]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
