module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Wall.Clip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One clipping error on the raw variable and one on its
posterior mean. Both use the raw second moment, even for a
mark selected from the observation table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Posterior Mesh
open Mesh.Height Mesh.Height.Variation
open StatisticalMechanics.LayerBridge.Exterior (read)

variable {I : Type} [Fintype I] {ν : Grid.Law} {r : ℕ} {X : Observable}
    {S : I × Fin 2 → Observable} {A : Finset Site} {L K : ℝ}
    {F : SpinConfiguration 2 × (I × Fin 2 → ℝ) → ℝ}

private theorem truncate {f g d z : ℝ} (hL : 0 < L) (hz : |z| ≤ 1) :
    f*z - g*z ≤ (Trim.clip L f-d)*z + (f^2/L + |g-d|) := by
  have h₁ : (f-Trim.clip L f)*z ≤ f^2/L := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans (clip_error_sq hL f)
  have h₂ : (d-g)*z ≤ |g-d| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_sub_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) hz
  linarith only [h₁,h₂]

private theorem upper (hν : IsFreeBoundaryState betaChi ν)
    (hS : ∀ u, Measurable (S u)) (hm : Measurable F)
    (hi : ∀ y, Integrable (fun σ => F (σ,y)) ν.toMeasure)
    (ha : ∀ y, DependsOn (fun σ => F (σ,y)) (A : Set Site))
    (hb : Cluster.Square (ν.toMeasure.prod (Grid.noise I)) (fun p => F (p.1,output S p)) K)
    (hx : WallTest r X) (hL : 0 < L) :
    (∫ p, F (p.1,output S p) * X p.1 ∂ν.toMeasure.prod (Grid.noise I)) -
      (∫ p, Posterior.sample ν S F p * X p.1 ∂ν.toMeasure.prod (Grid.noise I)) ≤
      L * Endpoint.tv ν S A (cubeWall r) + 2*K/L := by
  let μ := ν.toMeasure.prod (Grid.noise I)
  let G (p : SpinConfiguration 2 × (I × Fin 2 → ℝ)) := F (p.1,output S p)
  let U := Posterior.sample ν S F
  let D := Posterior.sample ν S (Trim.clip L ∘ F)
  have hG : Integrable G μ := hb.mean_integrable
  have hU : Integrable U μ := (integral_sample hS hm hG).1
  have hc := clip_test hL.le
  have hD : Integrable D μ := (integral_sample hS (hc.1.comp hm)
    ((hc.comp hb.measurable).integrable μ)).1
  have hX {Z : SpinConfiguration 2 × (I × Fin 2 → ℝ) → ℝ} (hZ : Integrable Z μ) :
      Integrable (fun p => Z p * X p.1) μ :=
    hZ.mul_bdd (hx.measurable.comp measurable_fst).aestronglyMeasurable (c := 1)
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hx.unit p.1)
  have h₁ : Integrable (fun p => Trim.clip L (G p) - D p) μ :=
    ((hc.comp hb.measurable).integrable μ).sub hD
  obtain ⟨hj,hj'⟩ := sample_clip_mean hS hm hi hb.integrable hL
  have h₂ := hb.integrable.div_const L
  have h := integral_mono ((hX hG).sub (hX hU)) ((hX h₁).add (h₂.add hj))
    (fun p => truncate hL (hx.unit p.1))
  rw [integral_sub' (hX hG) (hX hU),integral_add' (hX h₁) (h₂.add hj),
    integral_add' h₂ hj,integral_div] at h
  have h₃ := div_le_div_of_nonneg_right hb.le hL.le
  exact h.trans (add_le_add (clipped hν hS hm ha hx hL)
    ((add_le_add h₃ (hj'.trans h₃)).trans_eq (by ring)))

theorem posterior_gap (hν : IsFreeBoundaryState betaChi ν)
    (hS : ∀ u, Measurable (S u)) (hm : Measurable F)
    (hi : ∀ y, Integrable (fun σ => F (σ,y)) ν.toMeasure)
    (ha : ∀ y, DependsOn (fun σ => F (σ,y)) (A : Set Site))
    (hb : Cluster.Square (ν.toMeasure.prod (Grid.noise I)) (fun p => F (p.1,output S p)) K)
    (hx : WallTest r X) (hL : 0 < L) :
    |(∫ p, F (p.1,output S p) * X p.1 ∂ν.toMeasure.prod (Grid.noise I)) -
      (∫ p, Posterior.sample ν S F p * X p.1 ∂ν.toMeasure.prod (Grid.noise I))| ≤
      L * Endpoint.tv ν S A (cubeWall r) + 2*K/L := by
  have hn : WallTest r (-X) := ⟨hx.measurable.neg,fun _ _ e => congrArg Neg.neg (hx.support e),
    fun σ => by rw [Pi.neg_apply,abs_neg]; exact hx.unit σ⟩
  have h := upper hν hS hm hi ha hb hn hL
  simp only [Pi.neg_apply,mul_neg,integral_neg] at h
  exact abs_le.mpr ⟨by linarith only [h],upper hν hS hm hi ha hb hx hL⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
