module

public import ONModel3D.StatisticalMechanics.Prism.Ends
public import ONModel3D.StatisticalMechanics.Prism.Bridge
public import ONModel3D.StatisticalMechanics.Prism.Restriction
public import ONModel3D.StatisticalMechanics.Prism.Offset

/-! The entropy drop at the middle of the ordinary free cube controls
the two adjacent-layer readings at its exact center. In the indexing of
ising-ii/prism/bridge.md, lines 19–38, set L = n+1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open LayerChain

variable {N : ℕ+} {β : ℝ} {k : Fin 3} {B S : Finset Site}
  {ρ μ ν : ProbabilityMeasure (SpinConfiguration N)}

def middle (N : ℕ+) (hβ : 0 ≤ β) (k : Fin 3) (n : ℕ) : ℝ :=
  (spin N (face k (n+1)) hβ).loss n n

theorem center_test_bound (hβ : 0 ≤ β) (k : Fin 3) (n : ℕ) (τ : SpinConfiguration N)
    (F : C(Pattern N (face k (n+1)) × Pattern N (face k (n+1)),ℝ))
    (M : ℝ) (hM : ∀ z, |F z| ≤ M) :
    let B := face k (n+1)
    let P := (volumeLaw β (box (n+1)) 0 τ).toMeasure
    ((∫ σ, F (rowAt k B (-1) σ,rowAt k B 0 σ) ∂P) -
      (∫ σ, F (rowAt k B 0 σ,rowAt k B 1 σ) ∂P))^2 ≤ 8 * M^2 * middle N hβ k n := by
  let B := face k (n+1)
  let t := -((n+1:ℕ):ℤ)
  have ha := edge_eq_volume hβ (face_flat k (n+1)) t n (n+1) τ F
  have hb := edge_eq_volume hβ (face_flat k (n+1)) t (n+1) n τ F
  rw [show n+1+(n+1) = 2*(n+1) by omega,column_face,
    show t+n=(-1:ℤ) by unfold t; omega,neg_add_cancel] at ha
  rw [show n+1+1+n = 2*(n+1) by omega,column_face,
    show t+(↑(n+1:ℕ):ℤ)=0 by unfold t; omega,zero_add] at hb
  dsimp only
  rw [ha,hb]
  exact (spin N B hβ).center_bound n F M hM

theorem center_difference (hβ : 0 ≤ β) (k : Fin 3) (n : ℕ) (τ : SpinConfiguration N)
    (hS : S ⊆ face k (n+1)) (F G : C(Pattern N S,ℝ)) :
    let P := (volumeLaw β (box (n+1)) 0 τ).toMeasure
    ((∫ σ, F (shiftRead S (Pi.single k (-1)) σ) * G (shiftRead S 0 σ) ∂P) -
      (∫ σ, F (shiftRead S 0 σ) * G (shiftRead S (Pi.single k 1) σ) ∂P))^2 ≤
        8 * (‖F‖ * ‖G‖)^2 * middle N hβ k n := by
  have h := center_test_bound hβ k n τ (pairTest hS F G) _ (pairTest_bound hS F G)
  simp only [pairTest_apply] at h
  simpa only [rowAt,Pi.single_zero] using h

theorem step_of_middle {r : ℕ → ℕ} {τ : ℕ → SpinConfiguration N}
    (hβ : 0 < β) (hg : IsGibbsState β μ) (k : Fin 3)
    (hr : Tendsto r atTop atTop)
    (hc : MapClusterPt μ atTop (fun i => volumeLaw β (box (r i+1)) 0 (τ i)))
    (hd : Tendsto (fun i => middle N hβ.le k (r i)) atTop (𝓝 0)) :
    translate (Pi.single k 1) μ = μ := by
  apply translate_eq_of_center_cluster hβ hg k _ hc
  intro S hS F G
  have hlim := (hd.const_mul (8 * (‖F‖ * ‖G‖)^2)).sqrt
  rw [mul_zero,Real.sqrt_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hr.eventually (eventually_subset_face hS)] with i hi
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (center_difference hβ.le k (r i) (τ i) hi F G)

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
