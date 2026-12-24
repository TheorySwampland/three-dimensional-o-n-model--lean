module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Positivity
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Passing from smooth to continuous transverse readings in the comparison of
the zero-field spheres of all smaller radii with the unit spheres in a field,
uniform-phase-diagram/arm/conditional.md, lines 25–41. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open MeasureTheory LeeYang PhaseDiagram
open PhaseDiagram.Length (pole pole_apply)

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} (u v : E → I) {J : E → ℝ}
  {h : I → ℝ} {a : Fin N} {G : (I → SpinSpace N) → ℝ}

/-- Erase the coordinate `a` at every site. -/
def erase (a : Fin N) : (I → SpinSpace N) →L[ℝ] (I → SpinSpace N) :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.id ℝ (SpinSpace N) -
    (EuclideanSpace.proj a : SpinSpace N →L[ℝ] ℝ).smulRight (pole a)).comp
      (ContinuousLinearMap.proj i)

omit [Fintype I] in
theorem erase_apply (x : I → SpinSpace N) (i : I) (k : Fin N) :
    erase a x i k = if k = a then 0 else x i k := by
  by_cases hk : k = a
  · subst hk
    simp [erase, pole_apply]
  · simp [erase, pole_apply, hk]

/-- The smooth functions among the continuous ones. -/
def smooth (I : Type*) [Fintype I] (N : ℕ+) : Subalgebra ℝ C(I → SpinSpace N, ℝ) where
  carrier := {f | ContDiff ℝ 1 f}
  mul_mem' hf hg := by
    rw [Set.mem_ofPred_eq] at *
    exact ContDiff.mul hf hg
  add_mem' hf hg := by
    rw [Set.mem_ofPred_eq] at *
    exact ContDiff.add hf hg
  algebraMap_mem' r := by
    rw [Set.mem_ofPred_eq]
    exact contDiff_const (c := r)

theorem mem_smooth {f : C(I → SpinSpace N, ℝ)} : f ∈ smooth I N ↔ ContDiff ℝ 1 f := by
  rw [smooth, ← SetLike.mem_coe]
  change f ∈ {f : C(I → SpinSpace N, ℝ) | ContDiff ℝ 1 f} ↔ _
  rw [Set.mem_ofPred_eq]

theorem smooth_separates : (smooth I N).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  obtain ⟨k, hk⟩ : ∃ k, x i k ≠ y i k := by
    by_contra hc
    push Not at hc
    exact hi (PiLp.ext hc)
  let L : (I → SpinSpace N) →L[ℝ] ℝ :=
    (EuclideanSpace.proj k : SpinSpace N →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i)
  exact ⟨L, ⟨⟨L, L.continuous⟩, mem_smooth.mpr L.contDiff, rfl⟩, hk⟩

/-- Nonnegativity at zero field for all radii passes to every field. -/
theorem nonneg_of_continuous (hN : 2 ≤ N.val) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i)
    (hG : Continuous G) (ht : Transverse a G)
    (h0 : ∀ r ∈ box I, 0 ≤ ∫ σ, weighted u v J h a G 0 (scale r σ) ∂prior I N) :
    0 ≤ ∫ σ, weighted u v J h a G 1 (scale 1 σ) ∂prior I N := by
  classical
  let B : Set (I → SpinSpace N) := Set.pi Set.univ fun _ => Metric.closedBall 0 1
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hmem {r : I → ℝ} (hr : r ∈ box I) (σ : I → Spin N) : scale r σ ∈ B := by
    intro i _
    rw [mem_closedBall_zero_iff, scale, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (hr i).1]
    exact (hr i).2
  have h1 : (1 : I → ℝ) ∈ box I := fun _ => ⟨zero_le_one, le_rfl⟩
  have hint (H : (I → SpinSpace N) → ℝ) (hH : Continuous H) (τ : ℝ) (r : I → ℝ) :
      Integrable (fun σ => weighted u v J h a H τ (scale r σ)) (prior I N) :=
    (continuous_reading u v hH continuous_const continuous_const
      continuous_id).integrable_of_hasCompactSupport (.of_compactSpace _)
  let Z := ∫ σ, weighted u v J h a (fun _ => 1) 1 (scale 1 σ) ∂prior I N
  have key (ε : ℝ) (hε : 0 < ε) :
      0 ≤ (∫ σ, weighted u v J h a G 1 (scale 1 σ) ∂prior I N) + 2 * ε * Z := by
    obtain ⟨g, hg, hga⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
        (smooth_separates (I := I) (N := N)) ⟨G, hG⟩ (hB.image (erase a).continuous) hε
    let H (x : I → SpinSpace N) : ℝ := g (erase a x) + ε
    have hH : ContDiff ℝ 1 H := ((mem_smooth.mp hg).comp (erase a).contDiff).add
      contDiff_const
    have htH : Transverse a H := fun x y hxy => by
      have : erase a x = erase a y := by
        funext i
        refine PiLp.ext fun k => ?_
        rw [erase_apply, erase_apply]
        split_ifs with hk
        · rfl
        · exact hxy i k hk
      simp only [H, this]
    have hc {x : I → SpinSpace N} (hx : x ∈ B) : G x ≤ H x ∧ H x ≤ G x + 2 * ε := by
      have h2 := hga _ (Set.mem_image_of_mem (erase a) hx)
      have h3 : G (erase a x) = G x := ht _ _ fun i k hk => by rw [erase_apply, ite_eq_right hk]
      change |g (erase a x) - G (erase a x)| < ε at h2
      rw [h3, abs_lt] at h2
      constructor <;> simp only [H] <;> linarith
    have h4 := nonneg_of_smooth u v hN hJ hh hH htH fun r hr => (h0 r hr).trans
      (integral_mono (hint G hG 0 r) (hint H hH.continuous 0 r) fun σ =>
        mul_le_mul_of_nonneg_left (hc (hmem hr σ)).1 (Real.exp_pos _).le)
    refine h4.trans ?_
    rw [← integral_const_mul, ← integral_add (hint G hG 1 1)
      ((hint (fun _ => 1) continuous_const 1 1).const_mul (2 * ε))]
    refine integral_mono (hint H hH.continuous 1 1) ((hint G hG 1 1).add
      ((hint (fun _ => 1) continuous_const 1 1).const_mul (2 * ε))) fun σ => ?_
    have h5 := mul_le_mul_of_nonneg_left (hc (hmem h1 σ)).2
      (Real.exp_pos (ambient u v J h a 1 (scale 1 σ))).le
    simp only [weighted]
    linarith
  have hl : Filter.Tendsto (fun ε : ℝ => (∫ σ, weighted u v J h a G 1 (scale 1 σ) ∂prior I N) +
      2 * ε * Z) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∫ σ, weighted u v J h a G 1 (scale 1 σ) ∂prior I N)) := by
    have : Continuous fun ε : ℝ => (∫ σ, weighted u v J h a G 1 (scale 1 σ) ∂prior I N) +
      2 * ε * Z := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hl (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => key ε hε)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
end
