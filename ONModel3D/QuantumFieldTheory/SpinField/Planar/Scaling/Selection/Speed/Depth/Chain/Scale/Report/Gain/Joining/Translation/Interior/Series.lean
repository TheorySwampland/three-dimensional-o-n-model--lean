module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Rate

/-! For one real parameter, normal convergence of the analytic readings and convergence of their differences from the physical readings imply the same local law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology
open Real (exp)
open Metric
open Finset hiding expect

variable {A : Type} [MeasurableSpace A] {T : ℕ → Tilt A}
    {s t : ℝ} {P : ℕ → Test A → ℂ → ℂ}

omit [MeasurableSpace A] in
theorem Guide.sum (h : Guide P s) (ht : |t| < s/2)
    {V : Finset Site} {f : Test A} (hf : Reads V f) :
    ∃ z : ℝ, Tendsto (fun m => (P m f t).re) atTop (𝓝 z) ∧
      HasSum (fun k => central P k f * t^k) z := by
  have hz : f ∘ Reference.shift 0 = f := by
    funext y
    exact congrArg f (funext fun i => by simp [Reference.shift])
  obtain ⟨M,hM⟩ := h.fixed hf
  have hm := hM 0
  rw [hz] at hm
  let F (m k : ℕ) := jet (P m f) k * t^k
  let G (k : ℕ) := central P k f * t^k
  have hp := half_pos h.positive
  have hr := half_lt_self h.positive
  have hs := (summable_geometric_of_lt_one (div_nonneg (abs_nonneg t) hp.le)
    ((div_lt_one hp).mpr ht)).mul_left M
  have ha (k : ℕ) : Tendsto (fun m => F m k) atTop (𝓝 (G k)) := (h.tends hf k).mul_const _
  have hb : ∀ᶠ m in atTop, ∀ k, ‖F m k‖ ≤ M * (|t| / (s/2))^k := by
    filter_upwards [hm] with m hm k
    dsimp only [F]
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    refine (mul_le_mul_of_nonneg_right (jet_le hm.1 hp hr hm.2 k)
      (pow_nonneg (abs_nonneg t) k)).trans_eq ?_
    rw [div_pow (|t|) (s/2),div_mul_eq_mul_div,mul_div_assoc]
  have hu : Summable G := hs.of_norm_bounded fun k =>
    le_of_tendsto (ha k).norm (hb.mono fun _ hu => hu k)
  refine ⟨∑' k, G k,?_,hu.hasSum⟩
  refine (tendsto_tsum_of_dominated_convergence hs ha hb).congr' ?_
  exact hm.mono fun _ he => (jet_series he.1 (ht.trans hr)).tsum_eq

theorem Consistent.measured (h : Consistent P T t) (hp : Guide P s) (ht : |t| < s/2)
    {V : Finset Site} {f : Test A} (hf : Reads V f) :
    ∃ z : ℝ, Tendsto (fun m => ((T m).mean ∅ f t).re) atTop (𝓝 z) ∧
      HasSum (fun k => central P k f * t^k) z := by
  obtain ⟨z,hz,hs⟩ := hp.sum ht hf
  refine ⟨z,?_,hs⟩
  simpa only [zero_add,sub_add_cancel] using (h.axis hf).add hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior
end
