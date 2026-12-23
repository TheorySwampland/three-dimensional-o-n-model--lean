module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Equal

/-! The factor of one mark near a pair of legs does not depend on the leg windows. Two windows are compared with their sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open Speed (mixed_ge common)
open scoped ENNReal Topology

variable {F : Field} {t C δ ε : ℝ} {B a b : Point 2 → ℝ} {ψ : ℕ → Point 2 → ℝ} {V : Ultrafilter ℕ}

namespace Setting
variable (S : Setting F t B C δ ψ V)
include S

/-- The crossed mark of two windows is at least the mark near the second endpoint times the legs. -/
theorem mixed_lower (ha : Held t B δ a) (hb : Held t B δ b) (h₀ : b ≠ 0) {c n : ℝ} (hc : 0 ≤ c)
    (hm : Tendsto (outer F ψ b) V (𝓝 c)) (hn : Tendsto (inner F ψ b b) V (𝓝 (c*F.J b b 0)))
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in V, ∀ᶠ k in V, |around F ψ b k l-c^2*F.J b b 0| ≤ ε)
    (hi : Tendsto (inner F ψ a b) V (𝓝 n)) : c*F.J a b 0 ≤ n := by
  have h := S.law
  have hA := h.positive_A b 0 hb.leg h₀ S.origin
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_mul]
    exact ge_of_tendsto' hi fun k => ENNReal.toReal_nonneg
  refine mixed_ge (A := F.A a 0) (B := F.A b 0) (Jaa := F.J a a 0) (Jbb := F.J b b 0) hc hA fun u hu => ?_
  have hu' := ha.leg.smul hu
  have hm' : Tendsto (fun k => (mass (ψ k) (F.w b 0)).toReal) V (𝓝 (c*F.A b 0)) :=
    (hm.mul_const (F.A b 0)).congr fun k => by rw [outer,div_mul_cancel₀ _ hA.ne']
  have hsum (k : ℕ) : inner F ψ (b+u • a) b k = inner F ψ b b k+u*inner F ψ a b k := by
    rw [inner,inner,inner,← ENNReal.toReal_ofReal hu,← ENNReal.toReal_mul,← ENNReal.toReal_add
      (S.cross_top hb.leg hb.leg k) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (S.cross_top ha.leg hb.leg k)),
      ENNReal.toReal_ofReal hu,← mass_mul hu]
    congr 1
    rw [mass,mass,mass,← lintegral_add_left (measurable_part (S.shell.mark k).continuous
      (S.measurable_n hb.leg hb.leg))]
    exact lintegral_congr fun y => by
      rw [(h.linear_n b 0 y hb.leg).add _ _ hb.leg hu',(h.linear_n b 0 y hb.leg).smul _ hu _ ha.leg,
        ENNReal.ofReal_add (h.n_nonneg hb.leg ..) (mul_nonneg hu ((h.linear_n b 0 y hb.leg).nonneg a ha.leg)),
        mul_add]
  have hn' : Tendsto (inner F ψ (b+u • a) b) V (𝓝 (c*F.J b b 0+u*n)) :=
    (hn.add (hi.const_mul u)).congr fun k => (hsum k).symm
  have hh := form_limit (sq_nonneg (F.A (b+u • a) 0)) (fun k l => ENNReal.toReal_nonneg)
    (S.around_comm hb.leg) S.free hs hm' hn' (S.form (hb.leg.add hu') hb.leg)
  have e₁ : F.A (b+u • a) 0 = F.A b 0+u*F.A a 0 := by
    rw [(h.linear_A 0).add _ _ hb.leg hu',(h.linear_A 0).smul _ hu _ ha.leg]
  have e₂ : F.J (b+u • a) (b+u • a) 0 = F.J b b 0+2*u*F.J a b 0+u^2*F.J a a 0 := by
    rw [(h.linear_J _ 0 (hb.leg.add hu')).add _ _ hb.leg hu',(h.linear_J _ 0 (hb.leg.add hu')).smul _ hu _ ha.leg,
      h.symm_J b,h.symm_J a,(h.linear_J b 0 hb.leg).add _ _ hb.leg hu',(h.linear_J b 0 hb.leg).smul _ hu _ ha.leg,
      (h.linear_J a 0 ha.leg).add _ _ hb.leg hu',(h.linear_J a 0 ha.leg).smul _ hu _ ha.leg,h.symm_J b a]
    ring
  rw [e₁,e₂] at hh
  exact hh

theorem inner_swap (ha : Held t B δ a) (hb : Held t B δ b) {n n' : ℝ}
    (h₁ : Tendsto (inner F ψ a b) V (𝓝 n)) (h₂ : Tendsto (inner F ψ b a) V (𝓝 n')) : n ≤ n' := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine le_of_tendsto_of_tendsto h₁ (h₂.add_const ε) (S.free ?_)
  filter_upwards [S.shell.swap S.law S.master ha.toUnder hb.toUnder hε] with k hk
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨S.cross_top hb.leg ha.leg k,ENNReal.ofReal_ne_top⟩) hk
  rwa [ENNReal.toReal_add (S.cross_top hb.leg ha.leg k) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at this

/-- One mark near the origin is a common multiple of the pair of legs for all controlled windows. -/
theorem mixed (ha : Held t B δ a) (hb : Held t B δ b) (h₀ : a ≠ 0) (h₁ : b ≠ 0) (ja : 0 < F.J a a 0)
    (jb : 0 < F.J b b 0) : ∃ c : ℝ, 0 ≤ c ∧
    Tendsto (outer F ψ a) V (𝓝 c) ∧ Tendsto (outer F ψ b) V (𝓝 c) ∧
      Tendsto (inner F ψ a a) V (𝓝 (c*F.J a a 0)) ∧ Tendsto (inner F ψ a b) V (𝓝 (c*F.J a b 0)) ∧
        Tendsto (inner F ψ b a) V (𝓝 (c*F.J a b 0)) ∧ Tendsto (inner F ψ b b) V (𝓝 (c*F.J b b 0)) := by
  have h := S.law
  have hw := ha.add hb
  have hw₀ : a+b ≠ 0 := fun he => h₀ (le_antisymm ((le_add_of_nonneg_right hb.leg.nonneg).trans_eq he)
    ha.leg.nonneg)
  have pa := h.positive_A a 0 ha.leg h₀ S.origin
  have pb := h.positive_A b 0 hb.leg h₁ S.origin
  have jw : 0 < F.J (a+b) (a+b) 0 := ja.trans_le ((h.J_le ha.leg hw.leg zero_le_one (by
    rw [one_smul]; exact le_add_of_nonneg_right hb.leg.nonneg) 0).trans_eq (by rw [one_pow,one_mul]))
  obtain ⟨ca,hca,a₁,a₂,a₃⟩ := S.mean ha h₀ ja
  obtain ⟨cb,hcb,b₁,b₂,b₃⟩ := S.mean hb h₁ jb
  obtain ⟨cw,hcw,w₁,w₂,w₃⟩ := S.mean hw hw₀ jw
  obtain ⟨_,_,k₁⟩ := S.inner_bound ha hb
  obtain ⟨_,_,k₂⟩ := S.inner_bound hb ha
  obtain ⟨nab,hab⟩ := Separation.bounded_limit V (.of_forall k₁)
  obtain ⟨nba,hba⟩ := Separation.bounded_limit V (.of_forall k₂)
  have e₁ : cw*(F.A a 0+F.A b 0) = ca*F.A a 0+cb*F.A b 0 := by
    refine tendsto_nhds_unique (w₁.mul_const _) (((a₁.mul_const (F.A a 0)).add
      (b₁.mul_const (F.A b 0))).congr fun k => ?_)
    have pw := h.positive_A (a+b) 0 hw.leg hw₀ S.origin
    rw [← (h.linear_A 0).add _ _ ha.leg hb.leg,outer,outer,outer,div_mul_cancel₀ _ pa.ne',
      div_mul_cancel₀ _ pb.ne',div_mul_cancel₀ _ pw.ne',← ENNReal.toReal_add (S.arm_top ha.leg k)
        (S.arm_top hb.leg k)]
    congr 1
    rw [mass,mass,mass,← lintegral_add_left (measurable_part (S.shell.mark k).continuous (S.measurable_w ha.leg))]
    exact lintegral_congr fun y => by
      rw [(h.linear_w 0 y).add _ _ ha.leg hb.leg,ENNReal.ofReal_add (h.w_nonneg ha.leg ..)
        (h.w_nonneg hb.leg ..),mul_add]
  have e₂ : ca*F.J a a 0+nab+nba+cb*F.J b b 0 = cw*(F.J a a 0+2*F.J a b 0+F.J b b 0) := by
    have eJ : F.J (a+b) (a+b) 0 = F.J a a 0+2*F.J a b 0+F.J b b 0 := by
      rw [(h.linear_J _ 0 hw.leg).add _ _ ha.leg hb.leg,h.symm_J a,h.symm_J b,
        (h.linear_J a 0 ha.leg).add _ _ ha.leg hb.leg,(h.linear_J b 0 hb.leg).add _ _ ha.leg hb.leg,
        h.symm_J b a]
      ring
    rw [eJ] at w₂
    refine tendsto_nhds_unique (((a₂.add hab).add hba).add b₂) (w₂.congr fun k => ?_)
    simp only [inner]
    rw [← ENNReal.toReal_add (S.cross_top ha.leg ha.leg k) (S.cross_top ha.leg hb.leg k),
      ← ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨S.cross_top ha.leg ha.leg k,S.cross_top ha.leg hb.leg k⟩)
        (S.cross_top hb.leg ha.leg k),← ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
          ⟨S.cross_top ha.leg ha.leg k,S.cross_top ha.leg hb.leg k⟩,S.cross_top hb.leg ha.leg k⟩)
            (S.cross_top hb.leg hb.leg k)]
    congr 1
    have m {p q : Point 2 → ℝ} (hp : Leg t p) (hq : Leg t q) :=
      measurable_part (S.shell.mark k).continuous (S.measurable_n hp hq)
    have m₂ : Measurable fun y => ENNReal.ofReal (ψ k y)*ENNReal.ofReal (F.n a a 0 y) +
        ENNReal.ofReal (ψ k y)*ENNReal.ofReal (F.n a b 0 y) := (m ha.leg ha.leg).add (m ha.leg hb.leg)
    have m₃ : Measurable fun y => ENNReal.ofReal (ψ k y)*ENNReal.ofReal (F.n a a 0 y) +
        ENNReal.ofReal (ψ k y)*ENNReal.ofReal (F.n a b 0 y) +
          ENNReal.ofReal (ψ k y)*ENNReal.ofReal (F.n b a 0 y) := m₂.add (m hb.leg ha.leg)
    simp only [mass]
    rw [← lintegral_add_left (m ha.leg ha.leg),← lintegral_add_left m₂,← lintegral_add_left m₃]
    refine lintegral_congr fun y => ?_
    have g {p q : Point 2 → ℝ} (hp : Leg t p) (hq : Leg t q) := (h.linear_n q 0 y hq).nonneg p hp
    rw [(h.linear_n _ 0 y hw.leg).add _ _ ha.leg hb.leg,(h.n_right ha.leg).add _ _ ha.leg hb.leg,
      (h.n_right hb.leg).add _ _ ha.leg hb.leg,ENNReal.ofReal_add (add_nonneg (g ha.leg ha.leg)
        (g ha.leg hb.leg)) (add_nonneg (g hb.leg ha.leg) (g hb.leg hb.leg)),ENNReal.ofReal_add
          (g ha.leg ha.leg) (g ha.leg hb.leg),ENNReal.ofReal_add (g hb.leg ha.leg) (g hb.leg hb.leg)]
    ring
  have l₁ := S.mixed_lower ha hb h₁ hcb b₁ b₂ b₃ hab
  have l₂ := S.mixed_lower hb ha h₀ hca a₁ a₂ a₃ hba
  rw [h.symm_J b a] at l₂
  have he := le_antisymm (S.inner_swap ha hb hab hba) (S.inner_swap hb ha hba hab)
  obtain ⟨r₁,r₂⟩ := common pa pb ja jb
    (h.plain a b 0 ha.leg hb.leg S.origin) e₁ e₂ l₁ l₂ he
  subst r₁
  exact ⟨ca,hca,a₁,b₁,a₂,r₂ ▸ hab,r₂ ▸ he ▸ hba,b₂⟩

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
