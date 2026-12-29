module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Boundary.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Smearing
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! At a fixed finite cutoff the approach has ordinary continuous
boundary values, given by the bounded real-time product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Filter MeasureTheory Set Complex
open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open Critical.Rotation (Plane)
open Projection.Entire.Energy.Insertion
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {k : ℕ}
    {φ : (Fin k → Plane) → ℝ} {χ : (Fin k → ℝ) → ℝ} {g : Config 2 k → ℝ}

def realValue (C : ℂ → E →L[ℂ] E) (Ω : E) (B : Fin k → E →L[ℂ] E) (u : Fin k → ℝ) :=
  ⟪Ω,chain C Ω k (fun i => ((increments u i : ℝ) : ℂ)) B⟫_ℂ

theorem increments_cast (u : Fin k → ℝ) (i : Fin k) :
    increments (fun j => (u j : ℂ)) i = ((increments u i : ℝ) : ℂ) := by
  unfold increments
  split <;> simp

theorem gap_ray (X : Config 2 k) (t : ℝ) (i : Fin k) :
    gaps (approach X (steps k) t) i =
      ((increments (fun j => X j 0) i : ℝ) : ℂ) + (t:ℂ)*I := by
  rw [gaps_approach,increments_cast]

theorem ray_positive (X : Config 2 k) {t : ℝ} (ht : 0 ≤ t) (i : Fin k) :
    0 ≤ (gaps (approach X (steps k) t) i).im := by
  simpa only [gap_ray,add_im,ofReal_im,mul_I_im,ofReal_re,zero_add] using ht

variable (h : Clock C Ω)

include h

theorem Clock.continuous_ray (B : Fin k → E →L[ℂ] E) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun X => amplitude C Ω B (approach X (steps k) t)) := by
  have hz : Continuous (fun X : Config 2 k => gaps (approach X (steps k) t)) := by
    refine (gaps_diff k).continuous.comp ?_
    unfold approach
    fun_prop
  have hv := continuousOn_univ.mp ((h.chain_continuous k B).comp hz.continuousOn
    (s := univ) (fun X _ => ray_positive X ht))
  exact continuous_const.inner hv

theorem Clock.ray_limit (B : Fin k → E →L[ℂ] E) (X : Config 2 k) :
    Tendsto (fun t : ℝ => amplitude C Ω B (approach X (steps k) t)) (𝓝[>] 0)
      (𝓝 (realValue C Ω B (fun i => X i 0))) := by
  let u := fun i => X i 0
  let z (t : ℝ) := gaps (approach X (steps k) t)
  have hz : Tendsto z (𝓝[>] 0)
      (𝓝[{v : Fin k → ℂ | ∀ i, 0 ≤ (v i).im}] (fun i => ((increments u i : ℝ) : ℂ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr fun i => ?_,?_⟩
    · have hc : Continuous (fun t : ℝ => ((increments u i : ℝ) : ℂ) + (t:ℂ)*I) := by fun_prop
      simpa only [z,gap_ray,u,ofReal_zero,zero_mul,add_zero] using
        (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ray_positive X (mem_Ioi.mp ht).le
  have hv := ((h.chain_continuous k B) _ (fun _ => by simp)).tendsto.comp hz
  exact tendsto_const_nhds.inner (𝕜 := ℂ) hv

theorem Clock.real_integral (B : Fin k → E →L[ℂ] E) (hg : Continuous g)
    (hc : HasCompactSupport g) (hm : (∫ y, φ y) = 1)
    (hs : ∀ u y, g (points u y) = χ u * φ y) :
    Tendsto (Interior.reading (amplitude C Ω B) (steps k) g 0)
      (𝓝[>] 0) (𝓝 (∫ u, realValue C Ω B u * (χ u : ℂ))) := by
  let R := ∑ i, ‖B i‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb (i) : ‖B i‖ ≤ R :=
    Finset.single_le_sum (f := fun i => ‖B i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  rw [← Transfer.time_smear_integral (G := realValue C Ω B) hm hs]
  unfold Interior.reading
  simp only [jet,pow_zero,one_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun X => R^k * ‖g X‖) ?_ ?_
    ((hg.integrable_of_hasCompactSupport hc).norm.const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((h.continuous_ray B (mem_Ioi.mp ht).le).mul
      (continuous_ofReal.comp hg)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine .of_forall fun X => ?_
    simp only [norm_mul,norm_real]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [h.unit,one_mul]
    exact h.chain_bound hR _ B (ray_positive X (mem_Ioi.mp ht).le) hb
  exact .of_forall fun X => (h.ray_limit B X).mul_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
