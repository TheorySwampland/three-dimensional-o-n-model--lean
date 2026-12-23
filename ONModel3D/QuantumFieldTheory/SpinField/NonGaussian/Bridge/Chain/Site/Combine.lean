module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Side

/-! Evaluate the comparison at a site. It is one inequality between products of alternating series, with the compared window either closing at the site or preceding all the other legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed
open LeeYang.Tilt (value compare)
open scoped ENNReal ComplexConjugate
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {a ψ b d : I → ℝ} {k : Kernel I} {c : ℝ≥0∞} {F : Reading I}

variable (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (hb : 0 ≤ b) (hd : 0 ≤ d)
include ha hψ hb hd

omit ha hψ hb hd in
/-- An operator with a finite reading of the vacuum. -/
def Tame (k : Kernel I) : Prop := ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Capped g k c

omit ha hψ hb hd in
theorem tame_mix {v w : I → ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) : Tame g (mix g v w) :=
  ⟨_,ENNReal.ofReal_ne_top,capped_mix hv hw⟩

omit ha hψ hb hd in
theorem tame_arm {v ψ w : I → ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) : Tame g (arm g v ψ w) :=
  capped_arm g hv hw

omit ha hψ hb hd in
variable {g} in
theorem Tame.cat {l : Kernel I} (hk : Tame g k) (hl : Tame g l) : Tame g (Site.cat k l) := by
  obtain ⟨c,hc,hk⟩ := hk
  obtain ⟨e,he,hl⟩ := hl
  exact ⟨_,ENNReal.mul_ne_top he hc,hk.cat hl⟩

omit hd in
/-- One negative leg behind an operator. -/
theorem Tame.first (hk : Tame g k) (h p : ℝ) (x : I) :
    sum g a ψ b h p k 0 (Pi.single x 1) =
      -Complex.I * ((h * wave g a ψ b h p (Site.cat k (mix g (spot x) a)) +
        2 * p * wave g a ψ b h p (Site.cat k (arm g (spot x) ψ b)) : ℝ) : ℂ) := by
  obtain ⟨c,hc,hk⟩ := hk
  rw [sum_first ha hψ hb hk hc]
  push_cast
  ring

omit hd in
/-- Two negative legs behind an operator. -/
theorem Tame.second (hk : Tame g k) (h p : ℝ) (x : I) :
    let W := wave g a ψ b h p
    let L := mix g (spot x) a
    let A := arm g (spot x) ψ b
    sum g a ψ b h p k 0 (Pi.single x 1 + Pi.single x 1) =
      -((h^2*W (Site.cat (Site.cat k L) L) +
          2*h*p*(W (Site.cat (Site.cat k L) A)+W (Site.cat (Site.cat k A) L)) +
        4*p^2*W (Site.cat (Site.cat k A) A)-2*W (Site.cat k (ring g x ψ)) : ℝ) : ℂ) := by
  intro W L A
  have hL := (hk.cat (tame_mix g (spot_nonneg x) ha)).first g ha hψ hb h p x
  have hA := (hk.cat (tame_arm g (ψ := ψ) (spot_nonneg x) hb)).first g ha hψ hb h p x
  obtain ⟨c,hc,hk⟩ := hk
  rw [sum_second ha hψ hb hk hc,hL,hA]
  have hI : Complex.I^2 = -1 := Complex.I_sq
  push_cast
  simp only [W,L,A]
  linear_combination (h*(h*wave g a ψ b h p (Site.cat (Site.cat k (mix g (spot x) a))
      (mix g (spot x) a))+2*p*wave g a ψ b h p (Site.cat (Site.cat k (mix g (spot x) a))
        (arm g (spot x) ψ b)))+2*p*(h*wave g a ψ b h p (Site.cat (Site.cat k (arm g (spot x) ψ b))
          (mix g (spot x) a))+2*p*wave g a ψ b h p (Site.cat (Site.cat k (arm g (spot x) ψ b))
            (arm g (spot x) ψ b)))) * hI

omit ha hψ hb hd in
theorem wave_idle (h p : ℝ) (k : Kernel I) : wave g a ψ b h p (cat idle k) = wave g a ψ b h p k := by
  simp only [wave,act_cat _ _ (measurable_chains ..),act_idle]

omit ha hψ hb hd in
theorem wave_idle_cat (h p : ℝ) (k l : Kernel I) :
    wave g a ψ b h p (cat (cat idle k) l) = wave g a ψ b h p (cat k l) := by
  simp only [wave,act_cat _ _ (measurable_chains ..),
    act_cat _ _ (measurable_act _ (measurable_chains ..)),act_idle]

/-- The comparison at one site of a finite graph. -/
theorem compare_waves (h p : ℝ) (x : I) :
    let W := wave g a ψ b h p
    let L := mix g (spot x) a
    let A := arm g (spot x) ψ b
    let D := mix g d b
    let X := mix g d (spot x)
    0 ≤ (p*h*W (cat D L)+2*p^2*W (cat D A)-W X) *
        (h^2*W (cat L L)+2*h*p*(W (cat L A)+W (cat A L))+4*p^2*W (cat A A)-2*W (ring g x ψ)) +
      (h*W L+2*p*W A) *
        (2*h*W (cat X L)+4*p*W (cat X A) -
          p*(h^2*W (cat (cat D L) L)+2*h*p*(W (cat (cat D L) A)+W (cat (cat D A) L)) +
            4*p^2*W (cat (cat D A) A)-2*W (cat D (ring g x ψ)))) := by
  intro W L A D X
  have k₀ : Tame g idle := ⟨1,ENNReal.one_ne_top,capped_idle g⟩
  have hv₁ := value_sum (d := d) g ha hψ hb h p x 1
  have hv₂ := value_sum (d := d) g ha hψ hb h p x 2
  have hs₁ := slope_sum (d := d) g ha hψ hb h p x 1
  have hs₂ := slope_sum (d := d) g ha hψ hb h p x 2
  rw [legsAt_one,k₀.first g ha hψ hb,wave_idle,wave_idle] at hv₁
  rw [legsAt_two,k₀.second g ha hψ hb,wave_idle_cat,wave_idle_cat,wave_idle_cat,wave_idle_cat,
    wave_idle] at hv₂
  rw [legsAt_one,side_first g ha hψ hb hd,(tame_mix g hd hb).first g ha hψ hb] at hs₁
  rw [legsAt_two,side_second g ha hψ hb hd,(tame_mix g hd hb).second g ha hψ hb,
    (tame_mix g hd (spot_nonneg x)).first g ha hψ hb] at hs₂
  have hI : Complex.I^2 = -1 := Complex.I_sq
  have e₁ (r : ℝ) : ((-Complex.I)^1 * (-Complex.I*(r:ℂ))).re = -r := by
    rw [show (-Complex.I)^1 * (-Complex.I*(r:ℂ)) = ((-r:ℝ):ℂ) by
      push_cast; linear_combination (r:ℂ) * hI,Complex.ofReal_re]
  have e₂ (r : ℝ) : ((-Complex.I)^2 * -(r:ℂ)).re = r := by
    rw [show (-Complex.I)^2 * -(r:ℂ) = (r:ℂ) by linear_combination -(r:ℂ) * hI,Complex.ofReal_re]
  have e₃ (r s : ℝ) : ((-Complex.I)^(1+1) * (-Complex.I*p*(-Complex.I*(r:ℂ))+(s:ℂ))).re = p*r-s := by
    rw [show (-Complex.I)^(1+1) * (-Complex.I*p*(-Complex.I*(r:ℂ))+(s:ℂ)) = ((p*r-s:ℝ):ℂ) by
      push_cast; linear_combination (p*r*(Complex.I^2-1)+s) * hI,Complex.ofReal_re]
  have e₄ (r s : ℝ) : ((-Complex.I)^(2+1) * (-Complex.I*p*(-(r:ℂ))+2*(-Complex.I*(s:ℂ)))).re =
      2*s-p*r := by
    rw [show (-Complex.I)^(2+1) * (-Complex.I*p*(-(r:ℂ))+2*(-Complex.I*(s:ℂ))) =
      ((2*s-p*r:ℝ):ℂ) by
        push_cast; linear_combination ((2*s-p*r)*(Complex.I^2-1)) * hI,Complex.ofReal_re]
  rw [e₁] at hv₁
  rw [e₂] at hv₂
  rw [e₃] at hs₁
  rw [e₄] at hs₂
  have hh := compare g 1 hψ x (b := windows a b d) (h' := ![0,0,1]) (p' := 0)
    (fun j => by fin_cases j <;> assumption) ![h,0,0] ![0,p,0]
    (fun j => by fin_cases j <;> simp) le_rfl 1
  rw [hv₁,hv₂,hs₁,hs₂] at hh
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
