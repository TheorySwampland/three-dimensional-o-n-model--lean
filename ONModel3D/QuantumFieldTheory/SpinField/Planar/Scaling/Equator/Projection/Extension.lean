module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entry
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Extending scalar strip tests in the real variable

A dense family of real vectors suffices. Real finite combinations of
the separately chosen scalar continuations descend to the real space
by the lower-edge estimate. Uniform convergence on the closed strip
then preserves both holomorphy and the endpoint tests.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Scalar

open UniqueCFT.Modular ClosedSubmodule Complex Filter
open scoped Topology InnerProductSpace Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {v : ℝ → H} {C : ℝ}

omit [CompleteSpace H] in
private theorem at_limit {ι : Type*} {e : ι → S.toClosedSubmodule.toSubmodule}
    (hd : DenseRange e) {B : ℂ → H →L[ℝ] ℂ}
    (hb : ∀ z ∈ Borchers.strip, ∀ x ∈ S.toClosedSubmodule, ‖B z x‖ ≤ C * ‖x‖)
    {A : ι → ℂ → ℂ} (ha : ∀ i, Entry v (e i).val (A i))
    (he : ∀ i, ∀ z ∈ Borchers.strip, B z (e i).val = A i z)
    (x : H) (hx : x ∈ S.toClosedSubmodule) : Entry v x (fun z => B z x) := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (hd ⟨x, hx⟩)
  choose a ha' using hu
  have h₁ : Tendsto (fun n => (e (a n)).val) atTop (𝓝 x) := by
    simpa only [ha', Function.comp_def] using (continuous_subtypeVal.tendsto _).comp ht
  have h₂ : Tendsto (fun n => C * ‖(e (a n)).val - x‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp h₁).const_mul C
  have h₃ : TendstoUniformlyOn (fun n => A (a n)) (fun z => B z x) atTop Borchers.strip := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [h₂.eventually_lt_const hε] with n hn z hz
    rw [dist_comm, ← he (a n) z hz, dist_eq_norm, ← map_sub]
    exact (hb _ hz _ (S.toClosedSubmodule.sub_mem (e _).property hx)).trans_lt hn
  refine ⟨(h₃.mono (Borchers.interior_le.trans Borchers.punctured_le)).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (ha (a n)).hol) Borchers.interior_open,
    h₃.continuousOn (Eventually.of_forall fun n => (ha (a n)).cont).frequently,
    ⟨C * ‖x‖, fun z hz => hb z hz x hx⟩, ?_, ?_⟩
  · intro t
    refine tendsto_nhds_unique (((B t).continuous.tendsto _).comp h₁)
      ((h₁.inner tendsto_const_nhds).congr fun n => ?_)
    exact ((he (a n) _ (Inclusion.base_point t)).trans ((ha (a n)).lower t)).symm
  · intro t
    refine tendsto_nhds_unique ((continuous_im.tendsto _).comp
      (((B (t + π * I)).continuous.tendsto x).comp h₁)) (tendsto_const_nhds.congr fun n => ?_)
    exact ((congrArg Complex.im (he (a n) _ (Inclusion.top_point t))).trans
      ((ha (a n)).upper t)).symm

/-- A bounded real orbit together with independent scalar continuations
on a dense real family determines the full tested strip. -/
theorem extend {ι : Type*} {b : ι → S.toClosedSubmodule.toSubmodule} (hd : DenseRange b)
    (hr : ∀ t, v t ∈ S.toClosedSubmodule) (hc : ∀ t, ‖v t‖ ≤ C)
    {A : ι → ℂ → ℂ} (ha : ∀ i, Entry v (b i).val (A i)) :
    ∃ B : ℂ → H →L[ℝ] ℂ, Data S v B ∧ ∀ i, ∀ z ∈ Borchers.strip, B z (b i).val = A i z := by
  let K := S.toClosedSubmodule.toSubmodule
  let e := Finsupp.linearCombination ℝ b
  let L (z : ℂ) := Finsupp.linearCombination ℝ (fun i => A i z)
  have he : DenseRange e := by
    intro x
    refine closure_mono ?_ (hd x)
    rintro _ ⟨i, rfl⟩
    exact ⟨Finsupp.single i 1, by simp only [e, Finsupp.linearCombination_single, one_smul]⟩
  have hcomb (w : ι →₀ ℝ) : Entry v (e w).val (fun z => L z w) := Entry.finite ha w
  have hnorm (z) (hz : z ∈ Borchers.strip) (w) : ‖L z w‖ ≤ C * ‖e w‖ :=
    (hcomb w).estimate hc hz
  let B (z : ℂ) := ((L z).extendOfNorm e).comp K.orthogonalProjectionOnto
  have hb (z) (hz : z ∈ Borchers.strip) (x : H) (hx : x ∈ S.toClosedSubmodule) :
      ‖B z x‖ ≤ C * ‖x‖ := by
    let y : K := ⟨x, hx⟩
    change ‖(L z).extendOfNorm e (K.orthogonalProjectionOnto y.val)‖ ≤ C * ‖y‖
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact LinearMap.norm_extendOfNorm_apply_le he C (hnorm z hz) y
  have heq (w) (z) (hz : z ∈ Borchers.strip) : B z (e w).val = L z w := by
    change (L z).extendOfNorm e (K.orthogonalProjectionOnto (e w).val) = L z w
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact LinearMap.extendOfNorm_eq he ⟨C, hnorm z hz⟩ w
  have hg := at_limit (S := S) he hb hcomb heq
  refine ⟨B, ⟨fun x hx => (hg x hx).hol, fun x hx => (hg x hx).cont,
    ⟨C, (norm_nonneg _).trans (hc 0), hb⟩, hr, fun t x hx => (hg x hx).lower t,
    fun t x hx => (hg x hx).upper t⟩, ?_⟩
  intro i z hz
  simpa only [e, L, Finsupp.linearCombination_single, one_smul] using heq (Finsupp.single i 1) z hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Scalar
end
