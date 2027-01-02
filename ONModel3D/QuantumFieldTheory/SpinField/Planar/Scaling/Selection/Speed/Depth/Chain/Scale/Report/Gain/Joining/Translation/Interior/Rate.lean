module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Guide
import Mathlib.Tactic.Linarith

/-! The central analytic functions determine a common sequence of coefficients independently of the calculation box. -/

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

def central (P : ℕ → Test A → ℂ → ℂ) : Series A :=
  fun k f => limUnder atTop (fun m => jet (P m f) k)

omit [MeasurableSpace A] in
theorem Guide.tends (h : Guide P s) {V : Finset Site} {f : Test A}
    (hf : Reads V f) (k : ℕ) :
    Tendsto (fun m => jet (P m f) k) atTop (𝓝 (central P k f)) := by
  obtain ⟨C,c,hc,he⟩ := h.close (V.card+k) k
  obtain ⟨n,hn⟩ := (window_contains V).exists
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨m,hm,hb,ht⟩ := (he.and ((eventually_ge_atTop (8*n)).and
    ((exp_tail hc C).eventually_lt_const hε))).exists
  refine ⟨m,fun l hl => ?_⟩
  rw [dist_comm,Real.dist_eq]
  exact lt_of_le_of_lt (hm n hb l hl k le_rfl ⟨V,hn,le_rfl,hf⟩) ht

omit [MeasurableSpace A] in
theorem Guide.bounded (h : Guide P s) : Bounded (central P) := by
  intro V f hf k
  obtain ⟨M,hm⟩ := h.fixed hf
  refine ⟨M/(s/2)^k,fun x => le_of_tendsto (h.tends (hf.shift x) k).abs ?_⟩
  filter_upwards [hm x] with m he
  exact jet_le he.1 (half_pos h.positive) (half_lt_self h.positive) he.2 k

theorem Consistent.rate (h : Consistent P T t) (hp : Guide P s) (p k : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, ∀ n : ℕ, 8*n ≤ m →
      ∀ r ≤ k, ∀ {f : Test A}, Fits (window n) p r f →
        |jet ((T m).mean ∅ f) r - central P r f| ≤ exp (-d*m) := by
  obtain ⟨C,c,hc,he⟩ := h.close p k
  obtain ⟨B,b,hb,hu⟩ := hp.close p k
  let d := min b c
  have hd : 0 < d := lt_min hb hc
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [he,hu,absorb (show -d < -(d/2) by linarith) (|C|+|B|)]
    with m hm hm' ht n hn r hr f hf
  have hv : |jet (P m f) r - central P r f| ≤ B * exp (-b*m) := by
    apply le_of_tendsto ((hp.tends hf.choose_spec.2.2 r).const_sub (jet (P m f) r)).abs
    filter_upwards [eventually_ge_atTop m] with l hl
    exact hm' n hn l hl r hr hf
  refine (abs_sub_le _ (jet (P m f) r) _).trans (le_trans ?_ ht)
  rw [add_mul]
  exact add_le_add ((hm n hn r hr hf).trans
    (mul_le_mul (le_abs_self _) (exp_compare (min_le_right ..) _) (Real.exp_pos _).le (abs_nonneg _)))
      (hv.trans (mul_le_mul (le_abs_self _) (exp_compare (min_le_left ..) _)
        (Real.exp_pos _).le (abs_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior
end
