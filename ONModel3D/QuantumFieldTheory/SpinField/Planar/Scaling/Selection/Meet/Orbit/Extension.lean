module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Weight
import Mathlib.Tactic.Positivity

/-! Extending posterior estimates from one finite input table.
Only unweighted square-integrable continuity is needed for passage
to the limit. Lower semicontinuity recovers every spatial weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Sample

open MeasureTheory Reference Filter Finset
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {B : Tests A E} {D : Tests A H}
    {p q : Letters A} {Q : Sample B q} {R : Sample D p} {L J : Exhaustion}
    {v w : ℕ → ℝ} {K : ℝ}

theorem localize_tendsto {f : ℕ → E} {g : E}
    (hf : Tendsto (fun n => Q.embed (f n)) atTop (𝓝 (Q.embed g))) (S : Finset Site) :
    Tendsto (fun n => Q.embed (Q.localize S (f n))) atTop (𝓝 (Q.embed (Q.localize S g))) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_
    (tendsto_iff_dist_tendsto_zero.mp hf))
  intro n
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,← map_sub]
  exact Q.localize_norm S _

theorem slice_tendsto {f : ℕ → E} {g : E}
    (hf : Tendsto (fun n => Q.embed (f n)) atTop (𝓝 (Q.embed g))) (L : Exhaustion) (j : ℕ) :
    Tendsto (fun n => Q.embed (Q.slice L j (f n))) atTop (𝓝 (Q.embed (Q.slice L j g))) := by
  cases j with
  | zero => exact localize_tendsto hf _
  | succ j =>
    simp only [slice,_root_.sub_apply,map_sub]
    exact (localize_tendsto hf _).sub (localize_tendsto hf _)

namespace LayerNorm

theorem lower (h : Q.LayerNorm L w) {f : ℕ → E} {g : E}
    (hf : Tendsto (fun n => Q.embed (f n)) atTop (𝓝 (Q.embed g)))
    (hk : ∀ n, ‖f n‖ ≤ K) : ‖g‖ ≤ K := by
  refine le_of_tendsto (h.sum g).tendsto_sum_nat (Eventually.of_forall fun N => ?_)
  have he : Tendsto (fun n => ∑ j ∈ range N, Q.amount L w (f n) j) atTop
      (𝓝 (∑ j ∈ range N, Q.amount L w g j)) :=
    tendsto_finsetSum _ fun j _ => (slice_tendsto hf L j).norm.const_mul (w j)
  exact le_of_tendsto he (Eventually.of_forall fun n => (h.finite (f n) N).trans (hk n))

/-- A single estimate on each finite cylinder suffices. Its cost
may depend on the support radius through the input weight w. -/
theorem extend (h : Q.LayerNorm L w) (h' : R.LayerNorm J v)
    {T : E →ₗ[ℝ] H} {c : ℝ} (hK : 0 ≤ K)
    (hc : ∀ f, ‖R.embed (T f)‖ ≤ c * ‖Q.embed f‖)
    (ht : ∀ n a, ‖T (B.expand (L.box n) a)‖ ≤
      K * (w n * ‖Q.embed (B.expand (L.box n) a)‖)) (f : E) :
    ‖T f‖ ≤ K * ‖f‖ := by
  have hu : Tendsto (fun n => R.embed (T (Q.localize (L.box n) f))) atTop
      (𝓝 (R.embed (T f))) := by
    have hm := (tendsto_iff_dist_tendsto_zero.mp
      (Q.embed.continuous.continuousAt.tendsto.comp (h.tendsto f))).const_mul c
    rw [mul_zero] at hm
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hm
    simp only [Function.comp_apply,dist_eq_norm,← map_sub]
    exact hc _
  apply h'.lower (f := fun n => T (Q.localize (L.box n) f)) hu
  intro n
  rw [← Q.sum_slice L n,map_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (h.finite f (n+1)) hK))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  obtain ⟨a,ha⟩ := Q.slice_expand L j f
  rw [amount,ha]
  exact ht j a

end LayerNorm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Sample
