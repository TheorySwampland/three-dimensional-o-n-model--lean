module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale.Angle

/-! Normalize the test separately for each fixed background, second
radius array and second angular configuration. The signs may use the
entire profile, including the integrated first array. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale

open MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side Vertex Pos)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype E] [Fintype V]
  (G : Graph N V E) {s y : ℝ}

def slice (s : ℝ) (F : Profile N V E × (Table V E → Circle) → ℝ≥0∞)
    (q : Background N V E) (U : Side E → ℝ) (ψ : Vertex V E → Circle) :=
  ∫⁻ T in {T : Side E → ℝ | Pos T}, ∫⁻ θ, ENNReal.ofReal (area T) *
    (ENNReal.ofReal (View.joint G s (fill q U T) (joinLeft ψ θ)) *
      F (fill q U T, joinLeft ψ θ)) ∂XY.product (Vertex V E)

theorem slice_eq (hs : 0 < s) (F : Profile N V E × (Table V E → Circle) → ℝ≥0∞)
    (q : Background N V E) (U : Side E → ℝ) (ψ : Vertex V E → Circle) :
    slice G s F q U ψ = ENNReal.ofReal (constant G s q U ψ) *
      ∫⁻ T in {T : Side E → ℝ | Pos T}, ∫⁻ θ,
        ENNReal.ofReal (Shift.base G.u G.v (amp G q true) s T θ) *
          F (fill q U T, joinLeft ψ θ) ∂XY.product (Vertex V E) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (Shift.measurable_pos E) fun T ht => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ => ?_
  rw [← mul_assoc, factor G hs q U ht, mul_assoc]

variable [DecidableEq V] [DecidableEq E] {l : Profile N V E → Side E → ℝ}

theorem slice_probe (hs : 0 < s) (hy : 0 < y) (hy' : y < 1/4) (b : Bool)
    (hb : ∀ p, Positive p → ∀ i, |l p i| ≤ 1)
    {q : Background N V E} (hq : ∀ j, 0 < q.2 j) {U : Side E → ℝ} (hu : Pos U)
    (ψ : Vertex V E → Circle) :
    slice G s (fun z => ENNReal.ofReal (Real.exp (test G s y b l z.1 z.2))) q U ψ ≤
      slice G s (fun _ => 1) q U ψ := by
  rw [slice_eq G hs, slice_eq G hs]
  simp only [test_fill, mul_one]
  exact mul_le_mul_right (Shift.integral_probe_mul G.u G.v (amp_nonneg G hq true)
    hs hy hy' b (l := fun T => l (fill q U T))
    (fun T ht => hb _ (fill_positive hq hu ht))) _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale
end
