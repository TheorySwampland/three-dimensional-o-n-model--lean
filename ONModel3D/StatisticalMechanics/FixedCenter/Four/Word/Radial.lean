module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Radius
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection.Support

/-! Integrating the local comparison for the good part of a single insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}

theorem lintegral_compare {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Set Ω} {T : Ω → Ω} {f g : Ω → ℝ} {C K : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (ht : Measurable T)
    (hmap : μ.map T ≤ ENNReal.ofReal C • μ) (hg : Measurable g)
    (h : ∀ᵐ x ∂μ.restrict D, f x ≤ K * g (T x)) :
    (∫⁻ x in D, ENNReal.ofReal (f x) ∂μ) ≤
      ENNReal.ofReal (C * K) * ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  calc
    _ ≤ ∫⁻ x in D, ENNReal.ofReal (K * g (T x)) ∂μ :=
      lintegral_mono_ae (h.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
    _ ≤ ∫⁻ x, ENNReal.ofReal (K * g (T x)) ∂μ :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal (g x) ∂μ.map T := by
      simp only [ENNReal.ofReal_mul hK, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_map hg.ennreal_ofReal ht]
    _ ≤ ENNReal.ofReal K *
        ∫⁻ x, ENNReal.ofReal (g x) ∂(ENNReal.ofReal C • μ) :=
      mul_le_mul_right (lintegral_mono' hmap le_rfl) _
    _ = _ := by
      rw [lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul hC, ← mul_assoc,
        mul_comm (ENNReal.ofReal K) (ENNReal.ofReal C)]

variable [Fintype V] [Fintype E] [Fintype J] [DecidableEq V] [DecidableEq E]
  (h : Lift G X Y i k q m) (hs : 0 < s) (hs' : s ≤ 1) (hL : 4 ≤ L)
  (ξ : J → XY.Charge (Table V E)) (hb : ∀ j, 0 ≤ b j)
include h hs hs' hL hb

theorem Lift.lintegral :
    (∫⁻ p in {p | Elevate.Good s L Y p}, ENNReal.ofReal (weight G s ξ b q p)
      ∂radial N V E) ≤ ENNReal.ofReal (expense G L X Y k m) *
        ∫⁻ p, ENNReal.ofReal (amplitude G p i k * weight G s ξ b (anchor i k) p)
          ∂radial N V E := by
  refine lintegral_compare (changePrice_pos G hL Y k m).le (volumePrice_pos N X Y).le
    (Elevate.measurable_change G s L X Y) (map_le G hs hL X Y)
    ((continuous_amplitude G i k).mul (continuous_weight G s ξ b (anchor i k))).measurable ?_
  filter_upwards [ae_restrict_of_ae (Projection.ae_positive N V E),
    ae_restrict_mem (Elevate.measurableSet_good s L Y)] with p hp hg
  exact h.pointwise hs hL hp hg ξ hb hs'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
