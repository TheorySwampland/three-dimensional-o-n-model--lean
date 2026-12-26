module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer.Expect

/-! Conditional pressure and the bounded change of the exterior law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer

open MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange continuous_exchange)
open Large.Plane (localRatio)
open Moderate (planar)
open Moderate.Coupling (Distinct shareWeight shareMean tilted)
open Moderate.Exchange (tableGain tableRatio)
open Split
open scoped unitInterval

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]

namespace Table

variable (P : Table N V E) {f g : (V → ℝ) → (V → ℝ) → ℝ}


def gain (f : (V → ℝ) → (V → ℝ) → ℝ) (d : V → ℝ) :=
  Real.log (mass d (f d) / mass d (P.common d))

def pressure (f : (V → ℝ) → (V → ℝ) → ℝ) :=
  Real.log ((∫ η, P.lift f η ∂prior V N) / partition P.H)

theorem gain_cont (hf : Continuous (Function.uncurry f)) (hp : ∀ d w, 0 < f d w) :
    Continuous (P.gain f) :=
  ((mass_cont hf).div (mass_cont P.common_cont)
    (fun d => (mass_strict P.common_cont P.common_pos d).ne')).log
    fun d => (div_pos (mass_strict hf hp d) (mass_strict P.common_cont P.common_pos d)).ne'

theorem common_le (d w) : P.common d w ≤ P.positive d w :=
  le_mul_of_one_le_right (P.common_pos d w).le
    (Moderate.Exchange.one_le_tableRatio P.ferro P.s _)

theorem part_le : partition P.H ≤ P.Z := P.between P.positive P.common_le P.positive_cont

theorem exp_gain (hf : Continuous (Function.uncurry f)) (hp : ∀ d w, 0 < f d w) (η) :
    P.lift P.common η * Real.exp (P.gain f (P.total η)) = P.lift f η := by
  rw [gain,Real.exp_log (div_pos (mass_strict hf hp _) (mass_strict P.common_cont P.common_pos _)),
    lift,lift,mul_assoc,mul_div_cancel₀ _ (mass_strict P.common_cont P.common_pos _).ne']

theorem lift_integral_pos (hf : Continuous (Function.uncurry f)) (hp : ∀ d w, 0 < f d w) :
    0 < ∫ η, P.lift f η ∂prior V N := by
  have hi := integral_exp_pos (μ := prior V N) (f := fun η => Real.log (P.lift f η))
    (((P.lift_cont hf).log fun η => (P.lift_pos hf hp η).ne').rexp.integrable_of_hasCompactSupport
      (.of_compactSpace _))
  simpa only [Real.exp_log (P.lift_pos hf hp _)] using hi

theorem tilt_le [DecidableEq V] {D t : ℝ} (hn : Network P.u P.v P.J D)
    (ht : t ≤ 1) (hs : ∀ e, |P.s e| ≤ t) {d : V → ℝ} (hd : Box d) :
    mass d (P.positive d) ≤ mass d (P.common d) * Real.exp (D*t^2*Fintype.card V) := by
  rw [Split.mass,Split.mass,← integral_mul_const]
  have hc : Continuous (fun q => (d,x d q)) := continuous_const.prodMk (x_cont d)
  apply integral_mono ((P.positive_cont.comp hc).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((P.common_cont.comp hc).mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
  exact fun q => Path.plus_le hd hn ht hs _ (hd.mem q)

theorem exp_pressure (hf : Continuous (Function.uncurry f)) (hp : ∀ d w, 0 < f d w) :
    Real.exp (P.pressure f) = (∫ η, P.lift f η ∂prior V N) / partition P.H :=
  Real.exp_log (div_pos (P.lift_integral_pos hf hp) P.part_pos)

end Table

theorem jensen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {B : ℝ} (hi : Integrable X μ) (he : Integrable (fun x => Real.exp (X x)) μ)
    (h : (∫ x, Real.exp (X x) ∂μ) ≤ Real.exp B) : (∫ x, X x ∂μ) ≤ B := by
  have h₁ : ∀ x, X x + (1-B) ≤ Real.exp (X x) / Real.exp B := by
    intro x
    rw [← Real.exp_sub,show X x + (1-B) = X x-B+1 by ring]
    exact Real.add_one_le_exp _
  have ht := integral_mono (hi.add (integrable_const (1-B))) (he.div_const _) h₁
  rw [integral_add' hi (integrable_const _),integral_div,integral_const,
    probReal_univ,one_smul] at ht
  linarith only [ht,(div_le_one (Real.exp_pos B)).mpr h]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer
end
