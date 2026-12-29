module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Strong

/-! # The same weak limit on the actual finite cylinder columns -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config hit)
open NonGaussian (betaChi)
open Light.Plane

variable {ν : ProbabilityMeasure Config}

private theorem column_error {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : H →L[ℂ] H} {K B : ℝ} (hF : ‖F‖ ≤ K)
    (x y u v : H) (hu : ‖u‖ ≤ 1) (hy : ‖y‖ ≤ B) :
    ‖⟪x,F y⟫_ℂ - ⟪u,F v⟫_ℂ‖ ≤ ‖x-u‖*(K*B) + K*‖y-v‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪u,F y⟫_ℂ _).trans ?_
  rw [← inner_sub_left,← inner_sub_right,← map_sub]
  have hK := (norm_nonneg _).trans hF
  apply add_le_add
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((F.le_opNorm y).trans (mul_le_mul hF hy (norm_nonneg _) hK)) (norm_nonneg _))
  exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hu).trans
    ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _))))

private theorem move_column {I : Type*} {E : I → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] {W : Filter I}
    (F : ∀ i, E i →L[ℂ] E i) (x y u v : ∀ i, E i) {K B : ℝ}
    (hF : ∀ i, ‖F i‖ ≤ K) (hy : ∀ i, ‖y i‖ ≤ B) (hu : ∀ᶠ i in W, ‖u i‖ ≤ 1)
    (hx : Tendsto (fun i => ‖x i-u i‖) W (𝓝 0))
    (hv : Tendsto (fun i => ‖y i-v i‖) W (𝓝 0)) {b : ℂ}
    (h : Tendsto (fun i => ⟪x i,F i (y i)⟫_ℂ) W (𝓝 b)) :
    Tendsto (fun i => ⟪u i,F i (v i)⟫_ℂ) W (𝓝 b) := by
  have hb := (hx.mul_const (K*B)).add (hv.const_mul K)
  rw [zero_mul,mul_zero,add_zero] at hb
  have hd : Tendsto (fun i => ⟪x i,F i (y i)⟫_ℂ - ⟪u i,F i (v i)⟫_ℂ) W (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [hu] with i hi
    exact column_error (hF i) (x i) (y i) (u i) (v i) hi (hy i)
  simpa only [sub_sub_cancel,sub_zero] using h.sub hd

attribute [local irreducible] restrict sampleAtom

variable {W : Ultrafilter (ℕ × ℕ)} {s t : Finset Bit}

theorem cylinder_limit (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (i : ℕ)
    (F : ∀ q : ℕ × ℕ, Wave.Layer (i,q) →L[ℂ] Wave.Layer (i,q))
    {K : ℝ} (hF : ∀ q, ‖F q‖ ≤ K) (z : Row s) (w : Row t) {b : ℂ}
    (h : Tendsto (fun q => ⟪restrict ν (i,q) (atom ν z),
        F q (restrict ν (i,q) (atom ν w))⟫_ℂ) W (𝓝 b)) :
    Tendsto (fun q => ⟪sampleAtom (i,q) z,F q (sampleAtom (i,q) w)⟫_ℂ) W (𝓝 b) := by
  exact move_column (E := fun q => Wave.Layer (i,q)) F
    (fun q => restrict ν (i,q) (atom ν z)) (fun q => restrict ν (i,q) (atom ν w))
    (fun q => sampleAtom (i,q) z) (fun q => sampleAtom (i,q) w) hF
    (fun q => Coarse.restrict_le (i,q) (atom ν w))
    ((eventually_bits hW s i).mono fun q hq => norm_sampleAtom_le (i,q) hq z)
    ((atom_limit hν (pure i) z).comp (eventually_row hW i))
    ((atom_limit hν (pure i) w).comp (eventually_row hW i)) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
