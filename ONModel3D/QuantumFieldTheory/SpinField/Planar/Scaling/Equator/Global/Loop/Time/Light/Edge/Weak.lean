module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Operator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Pullback

/-! # Weak operator limits of uniformly bounded families -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter
open scoped Topology InnerProductSpace

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def constantSection (ι : Type*) : H →ₗ[ℂ] Ultra.sections (fun _ : ι => H) where
  toFun x := ⟨fun _ => x, ⟨‖x‖, fun _ => le_rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def constantSpace (V : Ultrafilter ι) : H →ₗᵢ[ℂ] Ultra.Space V (fun _ : ι => H) where
  toLinearMap := (Ultra.vector V).comp (constantSection ι)
  norm_map' x := by
    change ‖Ultra.vector V (constantSection ι x)‖ = ‖x‖
    exact tendsto_nhds_unique (Ultra.norm_vector V (constantSection ι x))
      (tendsto_const_nhds (x := ‖x‖))

variable (V : Ultrafilter ι) (Z : ι → H →L[ℂ] H) {K : ℝ}
  (h : ∀ i, ‖Z i‖ ≤ K)

/-- Compress the ultraproduct operator to the isometric copy of the original
Hilbert space given by constant sections. -/
def weak : H →L[ℂ] H :=
  Recover.pullback (constantSpace V) (Ultra.operator V ⟨Z, ⟨K, h⟩⟩)

theorem weak_inner (x y : H) :
    Tendsto (fun i => ⟪x, Z i y⟫_ℂ) V (𝓝 ⟪x, weak V Z h y⟫_ℂ) := by
  rw [weak, Recover.pullback_inner]
  let A : Ultra.operators (fun _ : ι => H) := ⟨Z, ⟨K, h⟩⟩
  change Tendsto (fun i => ⟪x, Z i y⟫_ℂ) V
    (𝓝 ⟪Ultra.vector V (constantSection ι x), Ultra.operator V A
      (Ultra.vector V (constantSection ι y))⟫_ℂ)
  exact Ultra.matrix_element V A (constantSection ι x) (constantSection ι y)

theorem weak_norm_of_eventually {C : ℝ} (hC : ∀ᶠ i in V, ‖Z i‖ ≤ C) : ‖weak V Z h‖ ≤ C := by
  obtain ⟨i, hi⟩ := hC.exists
  have hc : 0 ≤ C := (norm_nonneg _).trans hi
  let A : Ultra.operators (fun _ : ι => H) := ⟨Z, ⟨K, h⟩⟩
  let S := Ultra.operator V A
  let J := (constantSpace (H := H) V).toContinuousLinearMap
  have hJ : ‖J‖ ≤ 1 := (constantSpace (H := H) V).norm_toContinuousLinearMap_le
  have hJ' : ‖J.adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map J).trans_le hJ
  change ‖(J.adjoint.comp S).comp J‖ ≤ C
  calc
    _ ≤ ‖J.adjoint.comp S‖ * ‖J‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖J.adjoint.comp S‖ := mul_le_of_le_one_right (norm_nonneg (J.adjoint.comp S)) hJ
    _ ≤ ‖J.adjoint‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖S‖ := mul_le_of_le_one_left (norm_nonneg S) hJ'
    _ ≤ C := Ultra.norm_operator V hc hC

theorem weak_norm : ‖weak V Z h‖ ≤ K :=
  weak_norm_of_eventually V Z h (.of_forall h)

/-- Norm convergence of the test vectors is compatible with the weak operator limit. -/
theorem weak_inner_of_tendsto {a b : ι → H} {x y : H}
    (hx : Tendsto a V (𝓝 x)) (hy : Tendsto b V (𝓝 y)) :
    Tendsto (fun i => ⟪a i, Z i (b i)⟫_ℂ) V (𝓝 ⟪x, weak V Z h y⟫_ℂ) := by
  obtain ⟨i, hi⟩ := (show ∀ᶠ i in V, ‖Z i‖ ≤ K from .of_forall h).exists
  have hK : 0 ≤ K := (norm_nonneg _).trans hi
  let error (i : ι) := ⟪a i, Z i (b i)⟫_ℂ - ⟪x, Z i y⟫_ℂ
  let bound (i : ι) := ‖a i - x‖ * (K * (‖y‖ + 1)) + ‖x‖ * (K * ‖b i - y‖)
  have hdx : Tendsto (fun i => ‖a i - x‖) V (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hx.sub (tendsto_const_nhds (x := x))).norm
  have hdy : Tendsto (fun i => ‖b i - y‖) V (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hy.sub (tendsto_const_nhds (x := y))).norm
  have hb : Tendsto bound V (𝓝 0) := by
    simpa only [bound, zero_mul, mul_zero, add_zero] using
      (hdx.mul_const (K * (‖y‖ + 1))).add ((hdy.const_mul K).const_mul ‖x‖)
  have herr : Tendsto error V (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [hy.norm.eventually_le_const (lt_add_one ‖y‖)] with i hi'
    have hZ (v : H) : ‖Z i v‖ ≤ K * ‖v‖ :=
      ((Z i).le_opNorm v).trans (mul_le_mul_of_nonneg_right (h i) (norm_nonneg v))
    have he : error i = ⟪a i - x, Z i (b i)⟫_ℂ + ⟪x, Z i (b i - y)⟫_ℂ := by
      simp only [error, inner_sub_left, map_sub, inner_sub_right, sub_add_sub_cancel]
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((hZ _).trans (mul_le_mul_of_nonneg_left hi' hK)) (norm_nonneg _))
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hZ _) (norm_nonneg _))
  simpa only [error, sub_add_cancel, zero_add] using herr.add (weak_inner V Z h x y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
