module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Arrival
import Mathlib.Tactic.Linarith

/-! The pairwise rate on finite sparse readings passes unchanged to their coefficient limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Real (exp)

variable {A : Type} [MeasurableSpace A] {T : ℕ → Tilt A}

def series (T : ℕ → Tilt A) : Series A :=
  fun k f => limUnder atTop (fun m => jet ((T m).mean ∅ f) k)

/-- The order and the site count are fixed before choosing the exponential rate.
The readings and the distances between their sites can depend on both trials. -/
def CauchyRate (T : ℕ → Tilt A) : Prop :=
  ∀ p k : ℕ, ∃ C c : ℝ, 0 < c ∧ ∀ᶠ m in atTop, ∀ n : ℕ, 8*n ≤ m →
    ∀ l ≥ m, ∀ r ≤ k, ∀ {f : Test A}, Fits (window n) p r f →
      |jet ((T m).mean ∅ f) r - jet ((T l).mean ∅ f) r| ≤ C * exp (-c*m)

theorem exp_tail {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (fun m : ℕ => C * exp (-c*m)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  simpa only [Function.comp_apply,neg_mul,mul_zero] using h.const_mul C

theorem absorb {u v : ℝ} (h : u < v) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * exp (u*n) ≤ exp (v*n) := by
  have ht := Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr h))
  filter_upwards [ht.eventually_ge_atTop C] with n hn
  refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans_eq ?_
  simp only [Function.comp_apply,← Real.exp_add,sub_mul,sub_add_cancel]

theorem CauchyRate.tends (h : CauchyRate T) {V : Finset Site} {f : Test A}
    (hf : Reads V f) (k : ℕ) :
    Tendsto (fun m => jet ((T m).mean ∅ f) k) atTop (𝓝 (series T k f)) := by
  obtain ⟨C,c,hc,he⟩ := h (V.card+k) k
  obtain ⟨n,hn⟩ := (window_contains V).exists
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨m,hm,hb,ht⟩ := (he.and ((eventually_ge_atTop (8*n)).and
    ((exp_tail hc C).eventually_lt_const hε))).exists
  refine ⟨m,fun l hl => ?_⟩
  rw [dist_comm,Real.dist_eq]
  exact lt_of_le_of_lt (hm n hb l hl k le_rfl ⟨V,hn,le_rfl,hf⟩) ht

theorem CauchyRate.close (h : CauchyRate T) (p k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in atTop, ∀ n : ℕ, 8*n ≤ m →
    ∀ r ≤ k, ∀ {f : Test A}, Fits (window n) p r f →
      |jet ((T m).mean ∅ f) r - series T r f| ≤ exp (-c*m) := by
  obtain ⟨C,c,hc,he⟩ := h p k
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [he,absorb (show -c < -(c/2) by linarith) C] with m hm hb n hn r hr f hf
  have hV := hf.choose_spec.2.2
  apply le_of_tendsto ((h.tends hV r).const_sub (jet ((T m).mean ∅ f) r)).abs
  filter_upwards [eventually_ge_atTop m] with l hl
  exact (hm n hn l hl r hr hf).trans hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
