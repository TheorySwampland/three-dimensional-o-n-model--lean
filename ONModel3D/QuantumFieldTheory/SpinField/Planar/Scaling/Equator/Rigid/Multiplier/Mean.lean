module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Cosine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Clip
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact boundary means of the real polynomial and an arbitrarily
small one-sided error in both boundary integrals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Set Polynomial Complex
open scoped Real

def arcTrace (a b : ℝ) (p : ℝ[X]) (r : ℝ) :=
  a + b * (1 - 2 * r) + source p r

def cost (R G : ℝ → ℝ) :=
  (∫ u in Ioo (-1 : ℝ) 1, baseWeight u * R u) + ∫ r in Ioo (0 : ℝ) 1, G r

variable {R G : ℝ → ℝ} {a b ε : ℝ}

/-- R is the continuous remainder after removing the affine part at
the diameter center. G is the opposite edge, in reverse order. -/
structure Matched (a b : ℝ) (R G : ℝ → ℝ) : Prop where
  diameter : ContinuousOn R (Icc (-1) 1)
  arc : ContinuousOn G (Icc 0 1)
  left : G 0 = a + b + R 1
  right : G 1 = a - b + R (-1)

theorem arc_continuous (a b : ℝ) (p : ℝ[X]) : Continuous (arcTrace a b p) :=
  (show Continuous (fun r : ℝ => a + b * (1 - 2 * r)) by fun_prop).add (source_continuous p)

theorem arc_mean (a b : ℝ) (p : ℝ[X]) :
    (∫ r in Ioo (0 : ℝ) 1, arcTrace a b p r) =
      a - ∫ u in Ioo (-1 : ℝ) 1, baseWeight u * p.eval u := by
  let f := fun r : ℝ => a + b * (1 - 2 * r)
  have hf : Continuous f := by unfold f; fun_prop
  have he : (∫ r in Ioo (0 : ℝ) 1, f r) = a := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    unfold f
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((show Continuous (fun r : ℝ => b * (1 - 2 * r)) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
        ((show Continuous (fun r : ℝ => 2 * r) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have hi : IntegrableOn f (Ioo 0 1) := hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hj : IntegrableOn (source p) (Ioo 0 1) :=
    (source_continuous p).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  change (∫ r in Ioo (0 : ℝ) 1, f r + source p r) = _
  rw [integral_add hi hj, he, projection_real, sub_eq_add_neg]

private theorem arc_zero (a b : ℝ) (p : ℝ[X]) :
    arcTrace a b p 0 = a + b + p.eval 1 := by
  have h : rim 0 = ((1 : ℝ) : ℂ) := by simp [rim, height]
  rw [arcTrace, source, h, show aeval ((1 : ℝ) : ℂ) p = ((p.eval 1 : ℝ) : ℂ) from
    aeval_algebraMap_apply_eq_algebraMap_eval _ _]
  simp

private theorem arc_one (a b : ℝ) (p : ℝ[X]) :
    arcTrace a b p 1 = a - b + p.eval (-1) := by
  have h : rim 1 = ((-1 : ℝ) : ℂ) := by norm_num [rim, height]
  rw [arcTrace, source, h, show aeval ((-1 : ℝ) : ℂ) p = ((p.eval (-1) : ℝ) : ℂ) from
    aeval_algebraMap_apply_eq_algebraMap_eval _ _]
  norm_num
  ring

private theorem mean_le {f g : ℝ → ℝ} {t u D : ℝ} (htu : t ≤ u)
    (hf : ContinuousOn f (Icc t u)) (hg : ContinuousOn g (Icc t u))
    (hle : ∀ x ∈ Icc t u, f x ≤ g x + D) :
    (∫ x in Ioo t u, f x) ≤ (∫ x in Ioo t u, g x) + (u - t) * D := by
  have hi : IntegrableOn f (Ioo t u) :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hj : IntegrableOn g (Ioo t u) :=
    (hg.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hk : IntegrableOn (fun _ => D) (Ioo t u) :=
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h := integral_mono_ae hi (hj.add hk)
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => hle x (Ioo_subset_Icc_self hx))
  rw [integral_add' hj hk, setIntegral_const, Real.volume_real_Ioo_of_le htu, smul_eq_mul] at h
  exact h

private theorem base_mem_weight {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    baseWeight u ∈ Icc (0 : ℝ) 1 := by
  unfold baseWeight
  have hs : u ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by simpa using abs_le.mpr hu)
  constructor <;> nlinarith

/-- Both errors are controlled pointwise by the same tolerance,
with the diameter error measured after removal of the double zero. -/
theorem Matched.trace (h : Matched a b R G) (he : 0 < ε) :
    ∃ p q : ℝ[X], (∀ u ∈ Icc (-1 : ℝ) 1, p.eval u - R u ∈ Ioo ε (3 * ε)) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, arcTrace a b p r - G r - height r * q.eval r ∈ Icc 0 (6 * ε) := by
  obtain ⟨p, hp⟩ := polynomial_above h.diameter he
  let F := fun r => arcTrace a b p r - G r
  have hc : ContinuousOn F (Icc 0 1) := (arc_continuous _ _ _).continuousOn.sub h.arc
  have h₀ : F 0 ∈ Ioo (0 : ℝ) (4 * ε) := by
    obtain ⟨h₁, h₂⟩ := hp 1 (by constructor <;> norm_num)
    unfold F
    rw [arc_zero, h.left]
    constructor <;> linarith
  have h₁ : F 1 ∈ Ioo (0 : ℝ) (4 * ε) := by
    obtain ⟨h₁, h₂⟩ := hp (-1) (by constructor <;> norm_num)
    unfold F
    rw [arc_one, h.right]
    constructor <;> linarith
  obtain ⟨q, hq⟩ := polynomial_below hc he h₀ h₁
  exact ⟨p, q, hp, hq⟩

/-- Simultaneous majorants. The error is measured after integration
against the singular weight, with the tangent at zero kept fixed. -/
theorem Matched.approximate (h : Matched a b R G) (he : 0 < ε) :
    ∃ p q : ℝ[X], (∀ u ∈ Icc (-1 : ℝ) 1, R u ≤ p.eval u) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, G r ≤ arcTrace a b p r - height r * q.eval r) ∧
      a - cost R G - 12 * ε ≤ ∫ r in Ioo (0 : ℝ) 1, height r * q.eval r := by
  obtain ⟨p, q, hp, hq⟩ := h.trace he
  have hu (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : R x ≤ p.eval x :=
    sub_nonneg.mp (he.le.trans (hp x hx).1.le)
  let F := fun r => arcTrace a b p r - G r
  have hc : ContinuousOn F (Icc 0 1) := (arc_continuous _ _ _).continuousOn.sub h.arc
  refine ⟨p, q, hu, fun r hr => ?_, ?_⟩
  · have hh := (hq r hr).1
    linarith
  have hb := mean_le (by norm_num : (-1 : ℝ) ≤ 1)
    (baseWeight_continuous.mul p.continuous).continuousOn
    (baseWeight_continuous.continuousOn.mul h.diameter) (D := 3 * ε) (by
      intro u hu'
      obtain ⟨_, h₂⟩ := base_mem_weight hu'
      have hh := mul_le_mul h₂ (hp u hu').2.le (sub_nonneg.mpr (hu _ hu')) zero_le_one
      change baseWeight u * p.eval u ≤ baseWeight u * R u + _
      linarith only [hh])
  have ht := mean_le zero_le_one hc (continuous_height.mul q.continuous).continuousOn
    (D := 6 * ε) (fun r hr => sub_le_iff_le_add'.mp (hq r hr).2)
  have hi : IntegrableOn (arcTrace a b p) (Ioo 0 1) :=
    (arc_continuous _ _ _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hj : IntegrableOn G (Ioo 0 1) :=
    (h.arc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  unfold F at ht
  rw [integral_sub hi hj, arc_mean] at ht
  unfold cost
  simp only [Pi.mul_apply] at hb ht
  linarith only [hb, ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
