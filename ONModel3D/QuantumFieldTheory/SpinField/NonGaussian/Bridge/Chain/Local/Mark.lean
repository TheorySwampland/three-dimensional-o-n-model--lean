module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Exist

/-! Normalised marks close to the origin and inside a narrow cone. Between two leg windows such a mark reads the pair of legs at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Metric
open scoped ENNReal Topology

variable {F : Field} {t κ ε δ : ℝ} {K : Set (Point 2)} {a b p : Point 2 → ℝ}

/-- A normalised mark near the origin, which reads the legs of the windows a, b and p. -/
structure Probe (F : Field) (t κ δ ε : ℝ) (a b p φ : Point 2 → ℝ) : Prop where
  mark : Mark t 0 φ
  even : ∀ y, φ (-y) = φ y
  small : ∀ y, φ y ≠ 0 → ‖y‖ ≤ δ
  slim : ∀ y, φ y ≠ 0 → y ∈ Local.slim κ
  first : |(mass φ (F.n a a 0)).toReal-F.J a a 0| ≤ ε
  mixed : |(mass φ (F.n a b 0)).toReal-F.J a b 0| ≤ ε
  other : |(mass φ (F.n b a 0)).toReal-F.J a b 0| ≤ ε
  last : |(mass φ (F.n b b 0)).toReal-F.J b b 0| ≤ ε
  cover : |(mass φ (F.n p p 0)).toReal-F.J p p 0| ≤ ε

theorem Frame.probe (S : Frame F K t) (hκ : 0 < κ) (hκ' : κ ≤ 1) (ha : Continuous a) (ha₀ : 0 ≤ a)
    (haK : ∀ q, a q ≠ 0 → q ∈ K) (ha' : a ≠ 0) (hb : Continuous b) (hb₀ : 0 ≤ b)
    (hbK : ∀ q, b q ≠ 0 → q ∈ K) (hb' : b ≠ 0) (hp : Continuous p) (hp₀ : 0 ≤ p)
    (hpK : ∀ q, p q ≠ 0 → q ∈ K) (hp' : p ≠ 0) (ja : 0 < F.J a a 0) (jb : 0 < F.J b b 0) (jp : 0 < F.J p p 0) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ φ, Probe F t κ δ ε a b p φ := by
  have h := S.law
  have ht := h.pos
  have h₀ : ‖(0 : Point 2)‖ < t := by rw [norm_zero]; exact ht
  have half : (1/2:ℝ) ≤ 1 := by norm_num
  obtain ⟨C,δ₁,c,ψ,hδ₁,hc,hset,hslim,hlow⟩ := S.setting hκ hκ'
  let V := hyperfilter ℕ
  have hV : (V:Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have T := hset V hV
  have ha₁ := (tower_held S.compact S.clear ht ha ha₀ haK).shrink hδ₁
  have hb₁ := (tower_held S.compact S.clear ht hb hb₀ hbK).shrink hδ₁
  have hp₁ := (tower_held S.compact S.clear ht hp hp₀ hpK).shrink hδ₁
  obtain ⟨c₀,_,o₁,o₂,i₁,i₂,i₃,i₄⟩ := T.mixed ha₁ hb₁ ha' hb' ja jb
  obtain ⟨c₁,_,o₃,_,_,_,_,i₅⟩ := T.mixed ha₁ hp₁ ha' hp' ja jp
  rw [tendsto_nhds_unique o₃ o₁] at i₅
  have hc₀ : 0 < c₀ := by
    obtain ⟨M,d,hM,hd,hcomp⟩ := S.near.compare _ _ (S.leg half) hb₁.leg jb
    have hA := h.positive_A b 0 hb₁.leg hb' h₀
    refine lt_of_lt_of_le (show 0 < c/(M+1)/F.A b 0 by positivity) (ge_of_tendsto o₂ (hV ?_))
    filter_upwards [T.shell.small d hd] with k hk
    refine div_le_div_of_nonneg_right ?_ hA.le
    refine (ENNReal.ofReal_le_iff_le_toReal (T.arm_top hb₁.leg k)).mp ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.div_le_of_le_mul' ((hlow k).trans ?_)
    rw [← mass_mul (by positivity)]
    refine mass_le fun y hy => (hcomp y (fun h₀ => ?_) (hk y hy)).trans
      (mul_le_mul_of_nonneg_right (by linarith only) (h.w_nonneg hb₁.leg ..))
    obtain ⟨η,hη,haw⟩ := (T.shell.mark k).away
    have := haw y hy
    rw [h₀,sub_zero,norm_zero] at this
    exact absurd hη (not_lt.mpr this)
  have key {f g : Point 2 → ℝ} {J : ℝ} (hh : Tendsto (inner F ψ f g) V (𝓝 (c₀*J))) :
      ∀ᶠ k in V, |(mass ((1/c₀) • ψ k) (F.n f g 0)).toReal-J| ≤ ε := by
    have h₁ := hh.const_mul (1/c₀)
    rw [← mul_assoc,one_div_mul_cancel hc₀.ne',one_mul] at h₁
    filter_upwards [Metric.tendsto_nhds.mp h₁ ε hε] with k hk
    rw [Real.dist_eq] at hk
    rw [mass_scale (by positivity),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    exact hk.le
  obtain ⟨k,⟨⟨⟨⟨k₁,k₂⟩,k₃⟩,k₄⟩,k₅⟩,k₆⟩ := (((((key i₁).and (key i₂)).and (key i₃)).and (key i₄)).and
    (hV (T.shell.small δ hδ))).and (key i₅) |>.exists
  have hz (y) (hy : ((1/c₀) • ψ k) y ≠ 0) : ψ k y ≠ 0 := right_ne_zero_of_mul hy
  exact ⟨(1/c₀) • ψ k,(T.shell.mark k).smul (by positivity),fun y => by
    rw [Pi.smul_apply,Pi.smul_apply,T.shell.even],fun y hy => k₅ y (hz y hy),fun y hy => hslim k y (hz y hy),
    k₁,k₂,k₃,k₄,k₆⟩

/-- A positive form which is nonpositive on the difference of the legs has rank one. -/
theorem rank_one {A A' J J' M : ℝ} (hp : ∀ u v : ℝ, 0 ≤ u^2*J+2*u*v*M+v^2*J')
    (hf : A'^2*J-2*A*A'*M+A^2*J' ≤ 0) : J*A'^2 = J'*A^2 ∧ M*A^2 = J*(A*A') := by
  have h₁ := hp A' (-A)
  have h₂ : A'^2*J-2*A*A'*M+A^2*J' = 0 := le_antisymm hf (by linarith only [h₁])
  have slope {x : ℝ} {y : ℝ} (h : ∀ u : ℝ, 0 ≤ 2*u*x+u^2*y) : x = 0 := by
    by_contra hx
    have := h (-x/(|y|+1))
    have hp : 0 < |y|+1 := by positivity
    have e : 2*(-x/(|y|+1))*x+(-x/(|y|+1))^2*y = -(x^2*(2*(|y|+1)-y)/(|y|+1)^2) := by field_simp; ring
    rw [e] at this
    have h₃ : 0 < x^2*(2*(|y|+1)-y)/(|y|+1)^2 := by
      have : 0 < 2*(|y|+1)-y := by linarith only [le_abs_self y,abs_nonneg y]
      positivity
    linarith only [this,h₃]
  have h₃ := slope (x := A'*J-A*M) (y := J) fun u => by
    have := hp (A'+u) (-A)
    linarith only [this,h₂]
  have h₄ := slope (x := A'*M-A*J') (y := J') fun u => by
    have := hp A' (-A+u)
    linarith only [this,h₂]
  constructor
  · linear_combination A'*h₃+A*h₄
  · linear_combination (-A)*h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
