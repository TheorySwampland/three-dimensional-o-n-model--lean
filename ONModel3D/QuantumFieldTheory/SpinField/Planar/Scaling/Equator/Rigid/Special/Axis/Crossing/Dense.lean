module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Concentrate

/-! The complex span of right-wedge windows is dense in the
physical one-leg spectrum. A single sequence of concentrating
windows suffices after the two null continuations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing

open Filter MeasureTheory Set Margin
open Turn (Event origin)
open Critical.Rotation (EnergyPoint)
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

variable {σ : Measure EnergyPoint} {τ : Measure ℝ} {q C : ℝ}

def probes (σ : Measure EnergyPoint) : Set (Lp ℂ 2 σ) :=
  {x | ∃ f : Event → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ right ∧
    ⇑x =ᵐ[σ] fun z => ∫ p, (f p : ℂ) * Boost.wave (origin p z)}

theorem dense [SigmaFinite σ] (hσ : ∀ᵐ z ∂σ, |z.2 0| ≤ z.1)
    (hm : σ.map Prod.fst = τ) (hq : 0 < q) (hcap : τ ≤ ENNReal.ofReal C • Spectral.weight q) :
    Dense (Submodule.span ℂ (probes σ) : Set (Lp ℂ 2 σ)) := by
  let W := Submodule.span ℂ (probes σ)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun y hy => ?_
  rw [Submodule.mem_bot]
  have hh (n : ℕ) : ∀ᵐ z ∂σ, concentratingTransform n z * conj (y z) = 0 := by
    let H := concentratingTransform_memLp hm hq hcap n
    let X := H.toLp _
    have hX : ⇑X =ᵐ[σ] concentratingTransform n := H.coeFn_toLp
    have hi : Integrable (fun z => concentratingTransform n z * conj (y z)) σ := by
      refine (L2.integrable_inner (𝕜 := ℂ) y X).congr ?_
      filter_upwards [hX] with z hz
      rw [hz,RCLike.inner_apply]
    apply unique hσ hi (concentratingWindow_compact n)
    intro a ha
    let Y := Margin.phase (origin a) (continuous_origin_frequency a) X
    have hY : Y ∈ probes σ := ⟨fun p => concentratingWindow n (p - a),
      (concentratingWindow_smooth n).comp (contDiff_id.sub contDiff_const),
      (concentratingWindow_compact n).comp_homeomorph (Homeomorph.subRight a),ha,
      phase_spacetime_translate (concentratingWindow n) a X hX⟩
    have he : ⟪y,Y⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hy _ (W.le_topologicalClosure (Submodule.subset_span hY))
    refine Eq.trans ?_ he
    rw [L2.inner_def,observe]
    apply integral_congr_ae
    filter_upwards [hX,Margin.phase_apply (origin a) (continuous_origin_frequency a) X] with z hx he'
    change _ = ⟪y z,Margin.phase (origin a) (continuous_origin_frequency a) X z⟫_ℂ
    rw [he',hx,RCLike.inner_apply]
    ac_rfl
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hh,Lp.coeFn_zero ℂ 2 σ] with z hz he
  rw [he]
  apply (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp
  have ht := (concentratingTransform_tendsto z).mul_const (conj (y z))
  rw [one_mul] at ht
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => (hz n).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing
end
