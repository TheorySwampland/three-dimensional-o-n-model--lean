module

public import ONModel3D.StatisticalMechanics.LayerChain.Product
public import ONModel3D.StatisticalMechanics.LayerChain.Exhaustion
public import ONModel3D.StatisticalMechanics.LayerChain.Strip
public import ONModel3D.StatisticalMechanics.CenterPlane.Observed
public import ONModel3D.StatisticalMechanics.CenterPlane.Geometry
import Mathlib.Tactic.Linarith

/-! Uniform replacement of the conditioning strip by the whole plane in
center-plane/short.md, lines 26–30. The same central square is visible
from every root in the inner cube. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open Filter MeasureTheory CenterPlane PhaseDiagram

theorem plane_box_subset_strip (k : Fin 3) {n : ℕ} {x : Site} (hx : x ∈ box n) :
    plane k ∩ (box n : Set Site) ⊆ strip k (2*n+1) x 0 := by
  rintro y ⟨hy, hb⟩
  refine ⟨hy, (Pressure.box_mem_iff _ _).mpr fun j => ?_⟩
  have hxj := (Pressure.box_mem_iff _ _).mp hx j
  have hyj := (Pressure.box_mem_iff _ _).mp hb j
  rw [Pi.add_apply]
  omega

variable {N : ℕ+}

theorem eventually_conditionalProduct (μ : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3)
    (F G H : C(SpinConfiguration N, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ box n,
      |conditionalProduct μ.toMeasure (observed N (strip k (2*n+1) x 0)) F G H -
        conditionalProduct μ.toMeasure (observed N (plane k)) F G H| ≤ ε := by
  let K := ‖F‖ + ‖G‖ + ‖H‖ + 1
  have hk : 0 < K := by unfold K; positivity
  let δ := ε / (2 * K^2)
  have hd : 0 < δ := by unfold δ; positivity
  let M (n : ℕ) := observed N (plane k ∩ (box n : Set Site))
  have hm : Monotone M := by
    have hbox : Monotone box := monotone_nat_of_le_succ Pressure.box_succ
    exact fun _ _ hab => observed_mono (fun _ hy => ⟨hy.1, hbox hab hy.2⟩)
  let ρ := μ.toMeasure
  have hc (T : C(SpinConfiguration N, ℝ)) :
      ∀ᶠ n in atTop, ∀ U : MeasurableSpace (SpinConfiguration N),
        M n ≤ U → U ≤ observed N (plane k) →
        (∫ σ, |(ρ[T | U]) σ - (ρ[T | observed N (plane k)]) σ| ∂ρ) ≤ δ := by
    rw [← iSup_observed N (plane k)]
    exact eventually_condExp_close hm (fun _ => observed_le _ _)
      (T.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) hd
  have hbound (T : C(SpinConfiguration N, ℝ)) (ht : ‖T‖ ≤ K) (σ : SpinConfiguration N) :
      |T σ| ≤ K := by
    rw [← Real.norm_eq_abs]
    exact (T.norm_coe_le_norm σ).trans ht
  have hF := hbound F (by unfold K; linarith [norm_nonneg G, norm_nonneg H])
  have hG := hbound G (by unfold K; linarith [norm_nonneg F, norm_nonneg H])
  have hH := hbound H (by unfold K; linarith [norm_nonneg F, norm_nonneg G])
  filter_upwards [hc F, hc H] with n hnF hnH x hx
  have hlo : M n ≤ observed N (strip k (2*n+1) x 0) :=
    observed_mono (plane_box_subset_strip k hx)
  have hhi : observed N (strip k (2*n+1) x 0) ≤ observed N (plane k) :=
    observed_mono fun _ hy => hy.1
  refine (abs_conditionalProduct_sub_le μ.toMeasure hk.le G.continuous.measurable hF hG hH
    (hnF _ hlo hhi) (hnH _ hlo hhi)).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity : 2 * K^2 ≠ 0)

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
