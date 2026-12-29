module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primitive
import Mathlib.Tactic.Linarith

/-! The uniform tail estimate passes convergence of finite ray
integrals to convergence of the complete primitive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Filter MeasureTheory Real Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s δ C : ℝ}

theorem primitive_tendsto {ι : Type*} {l : Filter ι} {V : ι → ℝ → E} {V₀ : ℝ → E}
    (hs : 0 < s) (hδ : 0 < δ) (hV₀ : ContinuousOn V₀ (Ici 0))
    (hfar₀ : ∀ r, s ≤ r → ‖V₀ r‖ ≤ C * (s^3)⁻¹ * (s/r)^δ / r)
    (he : ∀ᶠ i in l, ContinuousOn (V i) (Ici 0) ∧
      ∀ r, s ≤ r → ‖V i r‖ ≤ C * (s^3)⁻¹ * (s/r)^δ / r)
    (hfinite : ∀ R, s ≤ R →
      Tendsto (fun i => ∫ r in (0:ℝ)..R, V i r) l (𝓝 (∫ r in (0:ℝ)..R, V₀ r))) :
    Tendsto (fun i => ∫ r in Ioi 0, V i r) l (𝓝 (∫ r in Ioi 0, V₀ r)) := by
  have hdecay : Tendsto (fun R : ℝ => C * δ⁻¹ * (s^3)⁻¹ * (s/R)^δ) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop hδ).const_mul (C * δ⁻¹ * (s^3)⁻¹ * s^δ)
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    rw [Real.div_rpow hs.le hR.le, Real.rpow_neg hR.le]
    simp only [div_eq_mul_inv, mul_assoc]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨R, hR, hRε⟩ := ((eventually_ge_atTop s).and
    (hdecay.eventually_lt_const (show 0 < ε/3 by positivity))).exists
  have hb {U : ℝ → E} (hU : ContinuousOn U (Ici 0))
      (hfar : ∀ r, s ≤ r → ‖U r‖ ≤ C * (s^3)⁻¹ * (s/r)^δ / r) :
      dist (∫ r in Ioi 0, U r) (∫ r in (0:ℝ)..R, U r) < ε/3 := by
    rw [dist_eq_norm]
    exact (primitive_truncate_bound hs hδ hU hfar hR).trans_lt hRε
  filter_upwards [he, Metric.tendsto_nhds.mp (hfinite R hR) (ε/3) (by positivity)] with i hi hf
  refine (dist_triangle4 _ (∫ r in (0:ℝ)..R, V i r) (∫ r in (0:ℝ)..R, V₀ r) _).trans_lt ?_
  have h₁ := hb hi.1 hi.2
  have h₃ := hb hV₀ hfar₀
  rw [dist_comm] at h₃
  linarith

theorem primitive_continuousAt {X : Type*} [TopologicalSpace X] {V : X → ℝ → E} {x : X}
    (hs : 0 < s) (hδ : 0 < δ)
    (hV : ∀ z, ContinuousOn (V z) (Ici 0))
    (hfar : ∀ z r, s ≤ r → ‖V z r‖ ≤ C * (s^3)⁻¹ * (s/r)^δ / r)
    (hfinite : ∀ R, s ≤ R → ContinuousAt (fun z => ∫ r in (0:ℝ)..R, V z r) x) :
    ContinuousAt (fun z => ∫ r in Ioi 0, V z r) x :=
  primitive_tendsto hs hδ (hV x) (hfar x) (Eventually.of_forall fun z => ⟨hV z, hfar z⟩) hfinite

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
