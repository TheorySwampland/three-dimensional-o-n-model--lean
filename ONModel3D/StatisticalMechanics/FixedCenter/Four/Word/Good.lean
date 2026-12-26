module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Anchor

/-! Local transport on the good part of the actual one-time observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}

variable [Fintype V] [Fintype E] [Fintype J] [DecidableEq V] [DecidableEq E]
  (h : Lift G X Y i k q m) (hs : 0 < s) (hs' : s ≤ 1) (hL : 4 ≤ L)
  (ξ : J → XY.Charge (Table V E)) (hb : ∀ j, 0 ≤ b j)
include h hs hs' hL hb

theorem Lift.integral :
    (∫ p in {p | Elevate.Good s L Y p}, weight G s ξ b q p ∂radial N V E) ≤
      expense G L X Y k m *
        ∫ p, amplitude G p i k * weight G s ξ b (anchor i k) p ∂radial N V E := by
  have hi := (profile_plain G ξ b q hs).1
  have hj := (profile_anchor G ξ b hs i k).1
  have hp := (Projection.ae_positive N V E).mono fun p hpos =>
    weight_nonneg G hs ξ hb q hpos
  have ha := (Projection.ae_positive N V E).mono fun p hpos =>
    mul_nonneg (amplitude_nonneg G p i k) (weight_nonneg G hs ξ hb (anchor i k) hpos)
  have hc := (expense_pos G hL X Y k m).le
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (integral_nonneg_of_ae ha)),
    ENNReal.ofReal_mul hc, ofReal_integral_eq_lintegral_ofReal hj ha,
    ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_restrict_of_ae hp)]
  exact h.lintegral hs hs' hL ξ hb

theorem Lift.good :
    (∫ x in {x | Elevate.Good s L Y (View.record G s x)}, inserted G s ξ b q x ∂G.snap s) ≤
      expense G L X Y k m *
        ∫ x, Harmonic.endpoint G.a G.b G.c G.d k (x.1.1 i) * tilt G s ξ b x ∂G.snap s := by
  rw [profile_good G ξ b q hs, (profile_anchor G ξ b hs i k).2]
  exact h.integral hs hs' hL ξ hb

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
