module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer.Definition

/-! Continuous representatives of share integrals, including degenerate total radii. -/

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


omit [Fintype V] [Fintype E] in
theorem total_cont : Continuous P.total := Moment.continuous_total _ _ _ _
omit [Fintype V] in
theorem out_cont : Continuous P.out := Moment.continuous_exterior _ _ _ _ _ _ _

theorem common_cont : Continuous (Function.uncurry P.common) :=
  ((table_cont P.u P.v P.J).comp continuous_snd).mul
    ((table_cont P.u P.v P.J).comp (continuous_fst.sub continuous_snd))

theorem common_pos (d w) : 0 < P.common d w :=
  mul_pos (Moderate.Coupling.tableSum_pos _) (Moderate.Coupling.tableSum_pos _)

theorem positive_cont : Continuous (Function.uncurry P.positive) :=
  P.common_cont.mul ((Moderate.Exchange.continuous_tableRatio P.s).comp continuous_snd)

theorem negative_cont : Continuous (Function.uncurry P.negative) := by
  let G (p : (V → ℝ) × (V → ℝ)) := (p.1,p.1-p.2)
  have hc : Continuous G := continuous_fst.prodMk (continuous_fst.sub continuous_snd)
  change Continuous ((Function.uncurry P.positive) ∘ G)
  exact P.positive_cont.comp hc

theorem positive_pos (d w) : 0 < P.positive d w := mul_pos (P.common_pos _ _)
  (zero_lt_one.trans_le (Moderate.Exchange.one_le_tableRatio P.ferro _ _))

theorem negative_pos (d w) : 0 < P.negative d w := P.positive_pos _ _

theorem mass_cont (hf : Continuous (Function.uncurry f)) : Continuous (fun d => mass d (f d)) :=
  Moment.continuous_average (f := fun d q => f d (x d q))
    (hf.comp (continuous_fst.prodMk Moment.continuous_share))


theorem mass_strict (hf : Continuous (Function.uncurry f)) (hp : ∀ d w, 0 < f d w) (d) :
    0 < mass d (f d) := by
  have h : Continuous (fun q => f d (x d q)) := hf.comp (continuous_const.prodMk (x_cont d))
  have he := integral_exp_pos (μ := (volume : Measure (V → I)))
    (f := fun q => Real.log (f d (x d q)))
    ((h.log (fun q => (hp _ _).ne')).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  simpa only [Split.mass,Real.exp_log (hp _ _)] using he

theorem int_of_cont {F : (V → ℝ) → ℝ} (hc : Continuous F) :
    Integrable (fun η => F (P.total η)) P.γ :=
  (hc.comp P.total_cont).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem int_avg (hf : Continuous (Function.uncurry f)) (hp : ∀ d w, 0 < f d w)
    (hg : Continuous (Function.uncurry g)) :
    Integrable (fun η => avg (P.total η) (f (P.total η)) (g (P.total η))) P.γ := by
  have hh := mass_cont (f := fun d w => f d w * g d w) (hf.mul hg)
  have hm := hh.div (mass_cont hf) fun d => (mass_strict hf hp d).ne'
  apply (P.int_of_cont hm).congr
  filter_upwards [P.ae_box] with η hη
  have hw : Weight (P.total η) (f (P.total η)) :=
    ⟨hf.comp (continuous_const.prodMk continuous_id),fun w _ => hp _ w⟩
  exact (hw.integral hη (hg.comp (continuous_const.prodMk continuous_id)).continuousOn).symm

end Table

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer
end
