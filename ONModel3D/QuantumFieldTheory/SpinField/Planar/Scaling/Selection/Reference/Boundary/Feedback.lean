module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary.Output
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-! Two uses of the same depth-independent inverse. A nonlinear
perturbation produces the zero-source tilt. A linear perturbation
admits a single bounded linear response on all source directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary

open Set Filter Metric
open scoped Topology NNReal

variable {m : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V E : Fin (m+1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {D : Chain 𝕜 V E} {ρ : 𝕜} {C : ℝ}

namespace Stable

variable (h : Stable D ρ C)

include h in
theorem budget_nonneg : 0 ≤ budget C := by
  have hp : 0 ≤ price C := mul_nonneg (mul_nonneg (by norm_num) h.gain_nonneg)
    (add_nonneg (mul_nonneg (by norm_num) h.gain_nonneg) zero_le_one)
  exact (add_nonneg hp h.nonneg).trans (le_max_left _ _)

variable [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (E i)]

theorem norm_output : ‖h.output‖ ≤ budget C :=
  h.output.opNorm_le_bound h.budget_nonneg h.output_bound

/-- All small constant and nonlinear changes at both ends can be put
on the right-hand side of the weighted system. -/
theorem nonlinear (N : E 0 × (∀ i, V i) → (∀ i, V i)) {r : ℝ} (hr : 0 ≤ r)
    (h0 : budget C * ‖N 0‖ ≤ r/2)
    (hn : ∀ x, ‖x‖ ≤ r → ∀ y, ‖y‖ ≤ r →
      budget C * ‖N x - N y‖ ≤ (1/2) * ‖x-y‖) :
    ∃ x, ‖x‖ ≤ r ∧ ‖x‖ ≤ 2 * (budget C * ‖N 0‖) ∧
      D.Solves (scale ρ (N x)) x.1 (scale ρ x.2) ∧
      Tendsto (fun n => (h.output ∘ N)^[n] 0) atTop (𝓝 x) := by
  let S := closedBall (0 : E 0 × (∀ i, V i)) r
  let F := h.output ∘ N
  have hS (x : E 0 × (∀ i, V i)) : x ∈ S ↔ ‖x‖ ≤ r := by simp [S]
  have hz := (hS 0).mpr (by simpa using hr)
  have hF (x) (hx : x ∈ S) (y) (hy : y ∈ S) : ‖F x - F y‖ ≤ (1/2) * ‖x-y‖ := by
    rw [show F x - F y = h.output (N x - N y) from (map_sub _ _ _).symm]
    exact (h.output_bound _).trans (hn x ((hS x).mp hx) y ((hS y).mp hy))
  have hs (x) (hx : x ∈ S) : ‖F x‖ ≤ (1/2) * ‖x‖ + budget C * ‖N 0‖ := by
    have hc := hF x hx 0 hz
    rw [sub_zero] at hc
    exact (norm_le_norm_sub_add _ (F 0)).trans (add_le_add hc (h.output_bound _))
  have hm : MapsTo F S S := fun x hx =>
    (hS (F x)).mpr (by linarith only [hs x hx, (hS x).mp hx, h0])
  have hc : ContractingWith (1/2 : ℝ≥0) (hm.restrict F S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (F x.val) (F y.val) ≤ _ * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      hF x.val x.property y.val y.property
  obtain ⟨x, hx, he, ht, _⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete hm hz
    (edist_ne_top _ _)
  have hb := hs x hx
  rw [he.eq] at hb
  refine ⟨x, (hS x).mp hx, by linarith only [hb], ?_, ht⟩
  have ho := h.solves (N x)
  rwa [show h.output (N x) = x from he.eq] at ho

include h in
/-- In the first variation the feedback is linear. Invert it once for
the whole space of sources, retaining a uniform operator norm. -/
theorem linear (N : (E 0 × (∀ i, V i)) →L[𝕜] (∀ i, V i))
    (hn : budget C * ‖N‖ ≤ 1/2) :
    ∃ L : (∀ i, V i) →L[𝕜] E 0 × (∀ i, V i), ‖L‖ ≤ 2 * budget C ∧
      ∀ a, L a = h.output (a + N (L a)) ∧
        D.Solves (scale ρ (a + N (L a))) (L a).1 (scale ρ (L a).2) := by
  let U := h.output.comp N
  have hu : ‖U‖ ≤ 1/2 := (h.output.opNorm_comp_le N).trans
    ((mul_le_mul_of_nonneg_right h.norm_output (norm_nonneg _)).trans hn)
  let W := Units.oneSub U (by linarith only [hu])
  let L := (W.inv).comp h.output
  have he (a : ∀ i, V i) : L a - U (L a) = h.output a := by
    have hw := DFunLike.congr_fun W.val_inv (h.output a)
    exact hw
  have hp (a) : L a = h.output (a + N (L a)) := by
    rw [map_add]
    exact sub_eq_iff_eq_add.mp (he a)
  refine ⟨L, L.opNorm_le_bound (mul_nonneg (by norm_num) h.budget_nonneg) ?_, fun a =>
    ⟨hp a, ?_⟩⟩
  · intro a
    have hh := norm_le_norm_sub_add (L a) (U (L a))
    rw [he] at hh
    have hh' := (U.le_opNorm (L a)).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
    linarith only [hh, hh', h.output_bound a]
  · have ho := h.solves (a + N (L a))
    rwa [← hp a] at ho

end Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary
