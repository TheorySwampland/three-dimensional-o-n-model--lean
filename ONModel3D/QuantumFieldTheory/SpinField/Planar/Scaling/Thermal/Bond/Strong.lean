module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Translate

/-! Strong second-order convergence on changing fields, expressed
through common bounded continuous magnetic observations. Differences,
norms, inner products and the unit translation pass to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2}
    {u : ℕ → ℕ} (hS : IsRawField S) (f : RealTest) (hup : ∀ i, 0 < u i)

def Strong (x : ℕ → Vector ν) (v : Magnetic Q) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : Test, ‖v - probe Q F‖ < ε ∧
    ∀ᶠ i in atTop, ‖x i - read ν hS f (reciprocal (u i) (hup i)) F‖ < ε

variable {hS f hup} {x y : ℕ → Vector ν} {v w : Magnetic Q}

theorem Strong.sub (hx : Strong hS f hup x v) (hy : Strong hS f hup y w) :
    Strong hS f hup (fun i => x i - y i) (v - w) := by
  intro ε hε
  obtain ⟨F,hF,hF'⟩ := hx _ (half_pos hε)
  obtain ⟨G,hG,hG'⟩ := hy _ (half_pos hε)
  refine ⟨F-G, ?_, ?_⟩
  · have he : probe Q (F-G) = probe Q F - probe Q G :=
      map_sub (BoundedContinuousFunction.toLp 2 Q.toMeasure ℝ) _ _
    rw [he, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans_lt ((add_lt_add hF hG).trans_eq (add_halves ε))
  · filter_upwards [hF', hG'] with i hi hj
    have he (δ : Spacing) :
        read ν hS f δ (F-G) = read ν hS f δ F - read ν hS f δ G :=
      map_sub (ContinuousMap.toLp 2 ν.toMeasure ℝ) (sample ν hS f δ F) (sample ν hS f δ G)
    rw [he, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans_lt ((add_lt_add hi hj).trans_eq (add_halves ε))

theorem Strong.shift (hx : Strong hS f hup x v) (hν : IsFreeBoundaryState betaChi ν)
    (hQ : Invariant Q) :
    Strong hS f hup (fun i => moveBy hν (u i) (x i)) (motion hQ v) := by
  intro ε hε
  obtain ⟨F,hF,hF'⟩ := hx ε hε
  refine ⟨across F, ?_, ?_⟩
  · rwa [← motion_probe hQ, ← map_sub, LinearIsometry.norm_map]
  · filter_upwards [hF'] with i hi
    rwa [← moveBy_read hν, ← map_sub, LinearIsometry.norm_map]

variable (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
  atTop (𝓝 Q))
include hc

theorem Strong.norm (hx : Strong hS f hup x v) :
    Tendsto (fun i => ‖x i‖) atTop (𝓝 ‖v‖) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε / 3 := by positivity
  obtain ⟨F,hF,hF'⟩ := hx _ he
  have ht := (tendsto_read_sq ν hS f hc F).sqrt
  simp only [Real.sqrt_sq (norm_nonneg _)] at ht
  filter_upwards [hF', Metric.tendsto_nhds.mp ht _ he] with i hi hj
  let y := read ν hS f (reciprocal (u i) (hup i)) F
  have h₁ : dist ‖x i‖ ‖y‖ < ε / 3 := (dist_norm_norm_le _ _).trans_lt
    hi
  have h₂ : dist ‖probe Q F‖ ‖v‖ < ε / 3 := (dist_norm_norm_le _ _).trans_lt
    (by rwa [norm_sub_rev])
  exact (dist_triangle4 _ ‖y‖ ‖probe Q F‖ _).trans_lt
    ((add_lt_add (add_lt_add h₁ hj) h₂).trans_eq (by ring))

theorem Strong.inner (hx : Strong hS f hup x v) (hy : Strong hS f hup y w) :
    Tendsto (fun i => ⟪x i, y i⟫_ℝ) atTop (𝓝 ⟪v,w⟫_ℝ) := by
  have ht := (((hx.norm hc).pow 2 |>.add ((hy.norm hc).pow 2)).sub
    (((hx.sub hy).norm hc).pow 2)).div_const 2
  simp only [norm_sub_sq_real] at ht
  convert ht using 2 <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
