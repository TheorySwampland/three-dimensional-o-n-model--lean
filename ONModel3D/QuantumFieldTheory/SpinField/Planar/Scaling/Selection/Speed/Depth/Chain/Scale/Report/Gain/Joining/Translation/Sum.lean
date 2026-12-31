module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Tube
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Curry

/-! Recover actual cylinder probabilities by convergence of the Taylor sums on a common smaller disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] {T : ℕ → Tilt A} {s t : ℝ} {p : ℕ × ℕ → Letters A}

def Reports (T : ℕ → Tilt A) (p : ℕ × ℕ → Letters A) (t : ℝ) : Prop :=
  ∀ {V : Finset Site} {f : Test A}, Reads V f →
    ∀ᶠ m in atTop, Tendsto (fun j => expect (p (m,j)) f) atTop (𝓝 ((T m).mean ∅ f t).re)

theorem Tube.evaluates (h : Tube T s) (hc : CauchyRate T) (ht : |t| < s/2)
    {V : Finset Site} {f : Test A} (hf : Reads V f) :
    ∃ z : ℝ, Tendsto (fun m => ((T m).mean ∅ f t).re) atTop (𝓝 z) ∧
      HasSum (fun k => series T k f * t^k) z := by
  have hz : f ∘ Reference.shift 0 = f := by
    funext w
    refine congrArg f (funext fun x => ?_)
    simp [Reference.shift]
  obtain ⟨M,hM⟩ := h.fixed hf
  have hm := hM 0
  rw [hz] at hm
  let F (m k : ℕ) := jet ((T m).mean ∅ f) k * t^k
  let G (k : ℕ) := series T k f * t^k
  have hp := half_pos h.positive
  have hr := half_lt_self h.positive
  have hq := (div_lt_one hp).mpr ht
  have hs := (summable_geometric_of_lt_one (div_nonneg (abs_nonneg t) hp.le) hq).mul_left M
  have ha (k : ℕ) : Tendsto (fun m => F m k) atTop (𝓝 (G k)) :=
    (hc.tends hf k).mul_const _
  have hb : ∀ᶠ m in atTop, ∀ k, ‖F m k‖ ≤ M * (|t| / (s/2))^k := by
    filter_upwards [hm] with m hm k
    dsimp only [F]
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    refine (mul_le_mul_of_nonneg_right (jet_le (h.regular m hf) hp hr hm k)
      (pow_nonneg (abs_nonneg t) k)).trans_eq ?_
    rw [div_pow (|t|) (s/2),div_mul_eq_mul_div,mul_div_assoc]
  have hu : Summable G := hs.of_norm_bounded fun k =>
    le_of_tendsto (ha k).norm (hb.mono fun _ hu => hu k)
  refine ⟨∑' k, G k,?_,hu.hasSum⟩
  refine (tendsto_tsum_of_dominated_convergence hs ha hb).congr' ?_
  exact .of_forall fun m => (jet_series (h.regular m hf) (ht.trans hr)).tsum_eq

theorem Tube.localSeries (h : Tube T s) (hc : CauchyRate T) (ht : |t| < s/2)
    (he : Reports T p t) : LocalSeries (atTop.curry atTop) p (series T) t := by
  intro V f hf
  obtain ⟨z,hz,hs⟩ := h.evaluates hc ht hf
  refine ⟨z,?_,hs⟩
  intro W hW
  obtain ⟨O,hO,ho,hz'⟩ := mem_nhds_iff.mp hW
  refine mem_curry_iff.mpr ?_
  filter_upwards [he hf,hz.eventually (ho.mem_nhds hz')] with m hm hn
  exact (hm.eventually (ho.mem_nhds hn)).mono fun _ hi => hO hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
