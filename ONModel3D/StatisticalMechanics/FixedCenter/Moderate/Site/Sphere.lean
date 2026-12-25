module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Pendant
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Variation
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Integrals over the unit sphere of functions of one coordinate, moderate.md, section 4.
The rotations give an integration by parts, and this gives the weighted inequality of
Hardy type which replaces the computation with the explicit density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (turn Changes hasDerivAt_turn_coord generator)
open PhaseDiagram.Length (pole_apply inner_pole)

variable {N : ℕ+} {a c : Fin N}

theorem sphere_integrable {F : Spin N → ℝ} (hF : Continuous F) : Integrable F (sphereLaw N) :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Integration by parts in one coordinate, by the rotations of the plane of `a` and `c`. -/
theorem integral_parts (hac : a ≠ c) {ψ ψ' : ℝ → ℝ} (hd : ∀ y, HasDerivAt ψ (ψ' y) y)
    (hc : Continuous ψ') :
    ∫ t, t.val a ^ 2 * ψ' (t.val c) ∂sphereLaw N = ∫ t, t.val c * ψ (t.val c) ∂sphereLaw N := by
  have hψ : Continuous ψ := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  have hs (k : Fin N) : Continuous fun σ : Unit → Spin N => (σ ()).val k :=
    (continuous_spin k).comp (continuous_apply ())
  let F (σ : Unit → Spin N) : ℝ := (σ ()).val a * ψ ((σ ()).val c)
  let G (σ : Unit → Spin N) : ℝ :=
    (σ ()).val a ^ 2 * ψ' ((σ ()).val c) - (σ ()).val c * ψ ((σ ()).val c)
  have hF : Continuous F := (hs a).mul (hψ.comp (hs c))
  have hG : Continuous G := (((hs a).pow 2).mul (hc.comp (hs c))).sub ((hs c).mul (hψ.comp (hs c)))
  have hf : Changes a c (fun _ => 1) F G := fun t σ => by
    have h1 : HasDerivAt (fun z => (turn a c (fun _ => 1) z σ ()).val a)
        (-(turn a c (fun _ => 1) t σ ()).val c) t := by
      refine (hasDerivAt_turn_coord a c a _ t σ ()).congr_deriv ?_
      simp [generator, Infrared.planeGenerator_apply, inner_pole, pole_apply, hac]
    have h2 : HasDerivAt (fun z => (turn a c (fun _ => 1) z σ ()).val c)
        ((turn a c (fun _ => 1) t σ ()).val a) t := by
      refine (hasDerivAt_turn_coord a c c _ t σ ()).congr_deriv ?_
      simp [generator, Infrared.planeGenerator_apply, inner_pole, pole_apply, hac.symm]
    refine (h1.mul ((hd _).comp t h2)).congr_deriv ?_
    simp only [G, Function.comp_apply]
    ring
  have hz := LayerBridge.Capacity.variation (H := fun _ => (0:ℝ)) (D := fun _ => 0)
    continuous_const continuous_const hF hG (fun t _ => hasDerivAt_const t 0) hf
  have hm : MeasurePreserving (Function.eval ()) (prior Unit N) (sphereLaw N) :=
    measurePreserving_eval _ ()
  have hg : ∫ σ, G σ ∂prior Unit N = 0 := by
    simpa [mean, partition] using hz
  have hj : Continuous fun t : Spin N =>
      t.val a ^ 2 * ψ' (t.val c) - t.val c * ψ (t.val c) :=
    (((continuous_spin a).pow 2).mul (hc.comp (continuous_spin c))).sub
      ((continuous_spin c).mul (hψ.comp (continuous_spin c)))
  have hk : ∫ t, (t.val a ^ 2 * ψ' (t.val c) - t.val c * ψ (t.val c)) ∂sphereLaw N = 0 := by
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hj.aestronglyMeasurable]
    exact hg
  have h1 : Integrable (fun t : Spin N => t.val a ^ 2 * ψ' (t.val c)) (sphereLaw N) :=
    sphere_integrable (((continuous_spin a).pow 2).mul (hc.comp (continuous_spin c)))
  have h2 : Integrable (fun t : Spin N => t.val c * ψ (t.val c)) (sphereLaw N) :=
    sphere_integrable ((continuous_spin c).mul (hψ.comp (continuous_spin c)))
  rwa [integral_sub h1 h2, sub_eq_zero] at hk

theorem sum_sq (t : Spin N) : ∑ k, t.val k ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq t.val
  rwa [norm_eq_of_mem_sphere t, one_pow, eq_comm] at h

/-- The squares of the other coordinates share the rest of the unit length. -/
theorem integral_share (hac : a ≠ c) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ t, (1 - t.val c ^ 2) * φ (t.val c) ∂sphereLaw N =
      ((N : ℕ) - 1 : ℝ) * ∫ t, t.val a ^ 2 * φ (t.val c) ∂sphereLaw N := by
  have hs (k : Fin N) (hk : k ∈ Finset.univ.erase c) :
      ∫ t, t.val k ^ 2 * φ (t.val c) ∂sphereLaw N =
        ∫ t, t.val a ^ 2 * φ (t.val c) ∂sphereLaw N := by
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a k)
    have h1 (t : Spin N) : (rotateSpin U t).val k = t.val a := by
      change t.val (Equiv.swap a k k) = _
      rw [Equiv.swap_apply_right]
    have h2 (t : Spin N) : (rotateSpin U t).val c = t.val c := by
      change t.val (Equiv.swap a k c) = _
      rw [Equiv.swap_apply_of_ne_of_ne hac.symm (Finset.ne_of_mem_erase hk).symm]
    rw [← (rotateSpin_measurePreserving U).integral_comp (rotateSpin U).measurableEmbedding]
    simp only [h1, h2]
  have he (t : Spin N) : (1 - t.val c ^ 2) * φ (t.val c) =
      ∑ k ∈ Finset.univ.erase c, t.val k ^ 2 * φ (t.val c) := by
    have h := sum_sq t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at h
    rw [← Finset.sum_mul, eq_sub_of_add_eq' h]
  have hi (k : Fin N) : Integrable (fun t : Spin N => t.val k ^ 2 * φ (t.val c)) (sphereLaw N) :=
    sphere_integrable (((continuous_spin k).pow 2).mul (hφ.comp (continuous_spin c)))
  simp only [he]
  rw [integral_finsetSum _ fun k _ => hi k, Finset.sum_congr rfl hs, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub N.pos, Nat.cast_one]

theorem integral_sq (a : Fin N) : ∫ t, t.val a ^ 2 ∂sphereLaw N = 1 / (N : ℕ) := by
  have hs (k : Fin N) : ∫ t, t.val k ^ 2 ∂sphereLaw N = ∫ t, t.val a ^ 2 ∂sphereLaw N := by
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a k)
    have h1 (t : Spin N) : (rotateSpin U t).val k = t.val a := by
      change t.val (Equiv.swap a k k) = _
      rw [Equiv.swap_apply_right]
    rw [← (rotateSpin_measurePreserving U).integral_comp (rotateSpin U).measurableEmbedding]
    simp only [h1]
  have h := integral_finsetSum (μ := sphereLaw N) (f := fun k (t : Spin N) => t.val k ^ 2)
    Finset.univ fun k _ => sphere_integrable ((continuous_spin k).pow 2)
  simp only [sum_sq, integral_const, probReal_univ, one_smul, hs, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [eq_div_iff (Nat.cast_ne_zero.mpr N.pos.ne'), mul_comm]
  exact h.symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site
end
