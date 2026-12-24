module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Gap.Clip
import Mathlib.Tactic.Linarith

/-! The Poincaré inequality on the unit cube for every function with continuous
partial derivatives, from an increasing observable whose partial derivatives
dominate its flux. Coordinates are clipped near the faces and the clipping is
then removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap

open Filter MeasureTheory
open scoped Classical Topology unitInterval

variable {V : Type} [Fintype V] {W T : (V → ℝ) → ℝ} {v D S : V → (V → ℝ) → ℝ} {c : V → ℝ}
  {F : (V → ℝ) → ℝ} {G : V → (V → ℝ) → ℝ}

theorem continuous_cubeIntegral {f : ℝ → (V → ℝ) → ℝ}
    (hf : Continuous fun p : ℝ × (V → ℝ) => f p.1 p.2) :
    Continuous fun η => cubeIntegral (f η) := by
  refine continuous_parametric_integral_of_continuous (s := Set.univ) ?_ isCompact_univ
    |>.congr fun η => by rw [setIntegral_univ]; rfl
  exact hf.comp (continuous_fst.prodMk (continuous_pi fun j => continuous_subtypeVal.comp
    ((continuous_apply j).comp continuous_snd)))

omit [Fintype V] in
theorem continuous_clip_pair :
    Continuous fun p : ℝ × (V → ℝ) => clipAll p.1 p.2 :=
  continuous_pi fun i => continuous_fst.max
    (((continuous_apply i).comp continuous_snd).min (continuous_const.sub continuous_fst))

omit [Fintype V] in
theorem clipAll_zero (x : V → I) : clipAll 0 (fun i => (x i).val) = fun i => (x i).val := by
  ext i
  simp [clipAll, clip, min_eq_left (x i).property.2, max_eq_right (x i).property.1]

theorem Drift.poincare (h : Drift W T v D S c) (hF : Continuous F) (hG : ∀ i, Continuous (G i))
    (hd : ∀ i, HasPartial F (G i) i) :
    cubeIntegral (fun t => Real.exp (W t) * F t ^ 2) -
        cubeIntegral (fun t => Real.exp (W t) * F t) ^ 2 /
          cubeIntegral (fun t => Real.exp (W t)) ≤
      cubeIntegral fun t => ∑ i, c i * (Real.exp (W t) * G i t ^ 2) := by
  have hexp : Continuous fun p : ℝ × (V → ℝ) => Real.exp (W p.2) :=
    Real.continuous_exp.comp (h.contW.comp continuous_snd)
  have hFc := hF.comp (continuous_clip_pair (V := V))
  have h1 := (continuous_cubeIntegral
    (f := fun η t => Real.exp (W t) * F (clipAll η t) ^ 2) (hexp.mul (hFc.pow 2))).tendsto 0
  have h2 := (continuous_cubeIntegral
    (f := fun η t => Real.exp (W t) * F (clipAll η t)) (hexp.mul hFc)).tendsto 0
  have h3 := (continuous_cubeIntegral
    (f := fun η t => ∑ i, c i * (Real.exp (W t) * G i (clipAll η t) ^ 2))
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hexp.mul
      (((hG i).comp continuous_clip_pair).pow 2)))).tendsto 0
  simp only [cubeIntegral, clipAll_zero] at h1 h2 h3 ⊢
  refine le_of_tendsto_of_tendsto
    ((h1.sub ((h2.pow 2).div_const _)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (h3.mono_left nhdsWithin_le_nhds) ?_
  have hs : ∀ᶠ η : ℝ in 𝓝[>] 0, η < 1 / 2 :=
    (eventually_lt_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hs, self_mem_nhdsWithin] with η hη hη0
  obtain ⟨K, hK⟩ := h.tame_clip hη0 hη.le hF hG hd
  exact h.class_bound hK

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap
end
