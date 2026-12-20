module

public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Kernel
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Pair
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Middle
public import ONModel3D.StatisticalMechanics.LayerBridge.Update

/-! Three-row comparison in os/vector/bridge.md, lines 97–105. The two
end tests are unchanged by the interior update. Removing the wall then
leaves the normalized bridge average of the middle test. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open MeasureTheory Prism LayerChain

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem triple_upper (hβ : 0 ≤ β) (hg : IsGibbsState β μ) (k : Fin 3) (L : ℕ)
    (t : ℤ) (r : ℕ) (f g l : C(Pattern N (face k L), ℝ))
    (hf : ∀ x, 0 ≤ f x) (hg' : ∀ x, 0 ≤ g x) (hl : ∀ x, 0 ≤ l x) :
    let B := face k L
    let A := spin N B hβ
    let X := rowAt (N := N) k B t
    let Y := rowAt (N := N) k B (t+1+r)
    let Z := rowAt (N := N) k B (t+(2*r : ℕ)+2)
    (∫ σ, f (X σ) * g (Y σ) * l (Z σ) ∂μ.toMeasure) ≤
      Real.exp (12 * |β| * (wall k L (t+1) (2*r)).card) *
        ∫ σ, f (X σ) * l (Z σ) * center A r g (X σ, Z σ) ∂μ.toMeasure := by
  intro B A X Y Z
  let D := column k B (t+1) (2*r)
  let Ω := column k B t (2*r+2)
  have hD : D ⊆ Ω := by
    unfold Ω
    rw [column_succ k B t (2*r+1), column_split_front]
    exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hX : Continuous X := continuous_rowAt _ _ _
  have hY : Continuous Y := continuous_rowAt _ _ _
  have hZ : Continuous Z := continuous_rowAt _ _ _
  let F : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => f (X σ) * g (Y σ) * l (Z σ),
      ((f.continuous.comp hX).mul (g.continuous.comp hY)).mul (l.continuous.comp hZ)⟩
  have hF (σ) : 0 ≤ F σ := mul_nonneg (mul_nonneg (hf _) (hg' _)) (hl _)
  have hi := F.continuous.integrable_of_hasCompactSupport (μ := μ.toMeasure) (.of_compactSpace _)
  have hc : Continuous (fun σ => f (X σ) * l (Z σ) * center A r g (X σ, Z σ)) :=
    ((f.continuous.comp hX).mul (l.continuous.comp hZ)).mul
      ((center A r g).continuous.comp (hX.prodMk hZ))
  have hj := hc.integrable_of_hasCompactSupport (μ := μ.toMeasure) (.of_compactSpace _)
  refine (integral_update_of_gibbs hg D hi).trans_le ?_
  rw [← integral_const_mul]
  refine integral_mono (integrable_update_of_gibbs hg D hi) (hj.const_mul _) fun σ => ?_
  refine (integral_update_le_gate β hD (neighborhood_inner k L t (2*r)) F hF σ).trans_eq ?_
  have he : (∫ η, g (Y (fillRegion D σ η)) * gateDensity β D Ω σ η ∂reference N D) =
      center A r g (X σ, Z σ) := by
    rw [center_ratio, show A.ρ = reference N B from spin_ρ N B hβ]
    exact gate_middle hβ (face_flat k L) t r σ g
  rw [← he, ← integral_const_mul (f (X σ) * l (Z σ))]
  congr 1
  apply integral_congr_ae
  filter_upwards with η
  have hx : X (fillRegion D σ η) = X σ := rowAt_left (face_flat k L) t (2*r) σ η
  have hz : Z (fillRegion D σ η) = Z σ := rowAt_right (face_flat k L) t (2*r) σ η
  simp only [F, ContinuousMap.coe_mk, hx, hz]
  ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
