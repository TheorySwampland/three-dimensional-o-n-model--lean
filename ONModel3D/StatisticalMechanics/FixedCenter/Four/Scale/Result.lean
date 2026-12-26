module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale.Slice
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.View.Profile

/-! The single-time exponential test on the full two-layer table. The
right side is the original mass, with no normalization assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale

open MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side Vertex Pos)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  (G : Graph N V E) {s y : ℝ}

theorem integral_joint (s : ℝ) {F : Profile N V E × (Table V E → Circle) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ z, ENNReal.ofReal (View.joint G s z.1 z.2) * F z ∂law N V E) =
      ∫⁻ q, ∫⁻ U, ∫⁻ ψ, slice G s F q U ψ ∂XY.product (Vertex V E)
        ∂Measure.pi (fun _ => Normal.radial) ∂outside N V E :=
  disintegrate ((View.continuous_joint G s).measurable.ennreal_ofReal.mul hF)

theorem integral_joint_one (s : ℝ) :
    (∫⁻ z, ENNReal.ofReal (View.joint G s z.1 z.2) ∂law N V E) =
      ∫⁻ q, ∫⁻ U, ∫⁻ ψ, slice G s (fun _ => 1) q U ψ ∂XY.product (Vertex V E)
        ∂Measure.pi (fun _ => Normal.radial) ∂outside N V E := by
  simpa only [mul_one] using integral_joint G s (F := fun _ => 1) measurable_const

variable [DecidableEq V] [DecidableEq E] {l : Profile N V E → Side E → ℝ}

theorem measurable_test (s y : ℝ) (b : Bool) (hl : Measurable l) :
    Measurable (Function.uncurry (test G s y b l)) :=
  Shift.measurable_probe G.u G.v b ((View.continuous_α G true).measurable.comp measurable_fst)
    measurable_const measurable_const (hl.comp measurable_fst)
    (Measurable.of_eval fun i => (measurable_pi_apply (i,true)).comp measurable_fst.snd)
    (Measurable.of_eval fun a => (measurable_pi_apply (true,a)).comp measurable_snd)

theorem integral_probe (hs : 0 < s) (hy : 0 < y) (hy' : y < 1/4) (b : Bool)
    (hl : Measurable l) (hb : ∀ p, Positive p → ∀ i, |l p i| ≤ 1) :
    (∫⁻ z, ENNReal.ofReal (View.joint G s z.1 z.2) *
        ENNReal.ofReal (Real.exp (test G s y b l z.1 z.2))
      ∂(Stream.radial N V E).prod (XY.product (Table V E))) ≤
    ∫⁻ z, ENNReal.ofReal (View.joint G s z.1 z.2)
      ∂(Stream.radial N V E).prod (XY.product (Table V E)) := by
  let F (z : Profile N V E × (Table V E → Circle)) := ENNReal.ofReal (Real.exp (test G s y b l z.1 z.2))
  have hF : Measurable F := (measurable_test G s y b hl).exp.ennreal_ofReal
  refine (integral_joint G s hF).trans_le (le_trans ?_ (integral_joint_one G s).symm.le)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_outside N V E] with q hq
  refine lintegral_mono_ae ?_
  filter_upwards [ae_radii (Side E)] with U hu
  exact lintegral_mono (slice_probe G hs hy hy' b hb hq hu)

theorem integral_probe_mul (hs : 0 < s) (hy : 0 < y) (hy' : y < 1/4) (b : Bool)
    (hl : Measurable l) (hb : ∀ p, Positive p → ∀ i, |l p i| ≤ 1) :
    (∫⁻ z, ENNReal.ofReal (View.joint G s z.1 z.2 * Real.exp (test G s y b l z.1 z.2))
      ∂(Stream.radial N V E).prod (XY.product (Table V E))) ≤
    ∫⁻ z, ENNReal.ofReal (View.joint G s z.1 z.2)
      ∂(Stream.radial N V E).prod (XY.product (Table V E)) := by
  simp only [ENNReal.ofReal_mul (joint_pos G hs _ _).le]
  exact integral_probe G hs hy hy' b hl hb

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale
end
