module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Split
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Localized

/-! Marks on shells of vanishing size around the origin. All arms and crossed marks of the shells are bounded in one unit for a master window, which controls every other leg window and its small translates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open scoped ENNReal Topology

/-- The leg b and its small translates are controlled by the master window B. -/
structure Under (t : ℝ) (B b : Point 2 → ℝ) : Prop where
  leg : Leg t b
  near : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : Point 2, ‖h‖ ≤ δ →
    Leg t (move h b) ∧ move h b ≤ b + ε • B
  le : ∃ C : ℝ, 0 ≤ C ∧ b ≤ C • B

/-- An even mark within δ whose arms and crossed marks are bounded, also when seen from the mark itself. -/
structure Round (F : Field) (t : ℝ) (B : Point 2 → ℝ) (P Q δ : ℝ) (φ : Point 2 → ℝ) : Prop where
  bound : 0 ≤ P
  bound' : 0 ≤ Q
  mark : Mark t 0 φ
  even : ∀ y, φ (-y) = φ y
  tiny : ∀ y, φ y ≠ 0 → ‖y‖ ≤ δ
  arm : mass φ (F.w B 0) ≤ ENNReal.ofReal P
  cross : mass φ (F.n B B 0) ≤ ENNReal.ofReal Q
  arm_at : ∀ y, φ y ≠ 0 → mass φ (fun z => F.w B 0 (z-y)) ≤ ENNReal.ofReal P
  cross_at : ∀ y, φ y ≠ 0 → mass φ (fun z => F.n B B 0 (z-y)) ≤ ENNReal.ofReal Q

/-- The arms and the crossed marks of the window B have finite mass near the origin. -/
structure Finite (F : Field) (B : Point 2 → ℝ) (δ : ℝ) : Prop where
  arm : ∫⁻ z in Metric.closedBall 0 δ, ENNReal.ofReal (F.w B 0 z) ≠ ⊤
  cross : ∫⁻ z in Metric.closedBall 0 δ, ENNReal.ofReal (F.n B B 0 z) ≠ ⊤

/-- A sequence of even marks shrinking to the origin, with bounded arms and crossed marks. -/
structure Shell (F : Field) (t : ℝ) (B : Point 2 → ℝ) (C δ : ℝ) (ψ : ℕ → Point 2 → ℝ) : Prop where
  round : ∀ k, Round F t B C C δ (ψ k)
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ y, ψ k y ≠ 0 → ‖y‖ ≤ ε
  light : Tendsto (fun k => ∫⁻ y, ENNReal.ofReal (ψ k y)) atTop (𝓝 0)

variable {F : Field} {t C D δ ε : ℝ} {B a b : Point 2 → ℝ} {ψ : ℕ → Point 2 → ℝ} {φ χ : Point 2 → ℝ}
  {x y z : Point 2}

namespace Shell
variable (hψ : Shell F t B C δ ψ)
include hψ

theorem bound : 0 ≤ C := (hψ.round 0).bound
theorem mark (k : ℕ) : Mark t 0 (ψ k) := (hψ.round k).mark
theorem even (k : ℕ) (y : Point 2) : ψ k (-y) = ψ k y := (hψ.round k).even y
theorem tiny (k : ℕ) (y : Point 2) (h : ψ k y ≠ 0) : ‖y‖ ≤ δ := (hψ.round k).tiny y h
theorem arm (k : ℕ) : mass (ψ k) (F.w B 0) ≤ ENNReal.ofReal C := (hψ.round k).arm
theorem cross (k : ℕ) : mass (ψ k) (F.n B B 0) ≤ ENNReal.ofReal C := (hψ.round k).cross

end Shell

theorem Under.add (ha : Under t B a) (hb : Under t B b) : Under t B (a+b) where
  leg := ha.leg.add hb.leg
  near ε hε := by
    obtain ⟨δ,hδ,h₁⟩ := ha.near (ε/2) (half_pos hε)
    obtain ⟨δ',hδ',h₂⟩ := hb.near (ε/2) (half_pos hε)
    refine ⟨min δ δ',lt_min hδ hδ',fun h hh => ?_⟩
    obtain ⟨h₃,h₄⟩ := h₁ h (hh.trans (min_le_left ..))
    obtain ⟨h₅,h₆⟩ := h₂ h (hh.trans (min_le_right ..))
    refine ⟨h₃.add h₅,fun q => ?_⟩
    have h₇ := h₄ q
    have h₈ := h₆ q
    simp only [move,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h₇ h₈ ⊢
    linarith only [h₇,h₈]
  le := by
    obtain ⟨C,hC,h₁⟩ := ha.le
    obtain ⟨D,hD,h₂⟩ := hb.le
    exact ⟨C+D,add_nonneg hC hD,by rw [add_smul]; exact add_le_add h₁ h₂⟩

/-- Small translates stay below one multiple of the master window. -/
theorem Under.shift (hb : Under t B b) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ b ≤ C • B ∧
    ∀ h : Point 2, ‖h‖ ≤ δ → Leg t (move h b) ∧ move h b ≤ C • B := by
  obtain ⟨C,hC,h₁⟩ := hb.le
  obtain ⟨δ,hδ,h₂⟩ := hb.near 1 one_pos
  have hB : 0 ≤ C • B := hb.leg.nonneg.trans h₁
  by_cases h₀ : 0 ≤ B
  · refine ⟨C+1,δ,by positivity,hδ,h₁.trans (smul_le_smul_of_nonneg_right (by linarith only) h₀),
      fun h hh => ⟨(h₂ h hh).1,(h₂ h hh).2.trans ?_⟩⟩
    rw [add_smul]
    exact add_le_add_left h₁ _
  · have hz : b = 0 := by
      obtain ⟨q,hq⟩ := not_forall.mp h₀
      have hC₀ : C = 0 := by
        by_contra hne
        exact hq (nonneg_of_mul_nonneg_right (hB q) (lt_of_le_of_ne hC (Ne.symm hne)))
      exact le_antisymm (h₁.trans_eq (by rw [hC₀,zero_smul])) hb.leg.nonneg
    exact ⟨0,1,le_rfl,one_pos,by rw [hz,zero_smul],fun h _ => by
      subst hz
      exact ⟨⟨continuous_const,le_rfl,.zero,fun _ h => absurd rfl h⟩,by rw [zero_smul]; exact le_rfl⟩⟩

theorem Law.w_nonneg (h : Law F t) (hb : Leg t b) (x y : Point 2) : 0 ≤ F.w b x y :=
  (h.linear_w x y).nonneg b hb

theorem Law.n_nonneg (h : Law F t) (hb : Leg t b) (x y : Point 2) : 0 ≤ F.n b b x y :=
  (h.linear_n b x y hb).nonneg b hb

theorem Law.w_le (h : Law F t) (hb : Leg t b) (hB : Leg t B) (hC : 0 ≤ C) (hh : b ≤ C • B)
    (x y : Point 2) : F.w b x y ≤ C*F.w B x y := (h.linear_w x y).scale_le hb hB hC hh

theorem Law.n_right (h : Law F t) (ha : Leg t a) : Linear t fun b => F.n a b x y := by
  simpa only [h.symm_n a] using h.linear_n a y x ha

theorem Law.s_right (h : Law F t) (ha : Leg t a) : Linear t fun b => F.s a b x y z := by
  simpa only [h.symm_s a] using h.linear_s a x z y ha

theorem Law.n_le (h : Law F t) (hb : Leg t b) (hB : Leg t B) (hC : 0 ≤ C) (hh : b ≤ C • B)
    (x y : Point 2) : F.n b b x y ≤ C^2*F.n B B x y := by
  refine ((h.linear_n b x y hb).scale_le hb hB hC hh).trans ?_
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h.n_right hB).scale_le hb hB hC hh) hC

theorem Law.s_le (h : Law F t) (hb : Leg t b) (hB : Leg t B) (hC : 0 ≤ C) (hh : b ≤ C • B)
    (x y z : Point 2) : F.s b b x y z ≤ C^2*F.s B B x y z := by
  refine ((h.linear_s b x y z hb).scale_le hb hB hC hh).trans ?_
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h.s_right hB).scale_le hb hB hC hh) hC

theorem Law.J_le (h : Law F t) (hb : Leg t b) (hB : Leg t B) (hC : 0 ≤ C) (hh : b ≤ C • B) (x : Point 2) :
    F.J b b x ≤ C^2*F.J B B x := by
  refine ((h.linear_J b x hb).scale_le hb hB hC hh).trans ?_
  rw [sq,mul_assoc,h.symm_J]
  exact mul_le_mul_of_nonneg_left ((h.linear_J B x hB).scale_le hb hB hC hh) hC

theorem mass_mul (hC : 0 ≤ C) (φ f : Point 2 → ℝ) :
    mass φ (fun y => C*f y) = ENNReal.ofReal C*mass φ f := by
  rw [mass,mass,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun y => by rw [ENNReal.ofReal_mul hC]; ring

theorem mass_le {f g : Point 2 → ℝ} (h : ∀ y, φ y ≠ 0 → f y ≤ g y) : mass φ f ≤ mass φ g :=
  mass_mono fun y hy => ⟨le_rfl,h y hy⟩

/-- The arms of any controlled leg on the shells are bounded. -/
theorem Shell.arm_le (hψ : Shell F t B C δ ψ) (h : Law F t) (hB : Leg t B) (hb : Leg t b) (hD : 0 ≤ D)
    (hh : b ≤ D • B) (k : ℕ) : mass (ψ k) (F.w b 0) ≤ ENNReal.ofReal (D*C) := by
  refine (mass_le fun y _ => h.w_le hb hB hD hh 0 y).trans ?_
  rw [mass_mul hD,ENNReal.ofReal_mul hD]
  exact mul_le_mul_right (hψ.arm k) _

theorem Shell.cross_le (hψ : Shell F t B C δ ψ) (h : Law F t) (hB : Leg t B) (hb : Leg t b) (hD : 0 ≤ D)
    (hh : b ≤ D • B) (k : ℕ) : mass (ψ k) (F.n b b 0) ≤ ENNReal.ofReal (D^2*C) := by
  refine (mass_le fun y _ => h.n_le hb hB hD hh 0 y).trans ?_
  rw [mass_mul (sq_nonneg D),ENNReal.ofReal_mul (sq_nonneg D)]
  exact mul_le_mul_right (hψ.cross k) _

/-- Two shells at the origin are bounded together, and so are one shell and a fixed mark. -/
theorem Law.split_le (h : Law F t) (hb : Leg t b) (hn : b ≠ 0) {M N P Q : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hφ : Mark t 0 φ) (hχ : Mark t 0 χ)
    (h₁ : mass φ (F.w b 0) ≤ ENNReal.ofReal M) (h₂ : mass φ (F.n b b 0) ≤ ENNReal.ofReal N)
    (h₃ : mass χ (F.w b 0) ≤ ENNReal.ofReal P) (h₄ : mass χ (F.n b b 0) ≤ ENNReal.ofReal Q) :
    double φ χ (F.s b b 0) ≤ ENNReal.ofReal (2*(M*Q+P*N)/F.A b 0) := by
  have h₀ : ‖(0 : Point 2)‖ < t := by rw [norm_zero]; exact h.pos
  have hA := h.positive_A b 0 hb hn h₀
  have hs := h.split hb h₀ hφ hχ
  have hfin : double φ χ (F.s b b 0) ≠ ⊤ :=
    ne_top_of_le_ne_top (h.form b b 0 (φ+χ) hb hb h₀ (hφ.add hχ)).2.2.1 (double_mono fun y z _ _ =>
      ⟨le_add_of_nonneg_right (hχ.nonneg y),le_add_of_nonneg_left (hφ.nonneg z),le_rfl⟩)
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hA).mpr ?_)
  rw [mul_comm]
  refine hs.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le_two)
  · exact mul_le_mul (ENNReal.toReal_le_of_le_ofReal hM h₁) (ENNReal.toReal_le_of_le_ofReal hQ h₄)
      ENNReal.toReal_nonneg hM
  · exact mul_le_mul (ENNReal.toReal_le_of_le_ofReal hP h₃) (ENNReal.toReal_le_of_le_ofReal hN h₂)
      ENNReal.toReal_nonneg hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
