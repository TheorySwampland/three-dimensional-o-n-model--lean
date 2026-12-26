module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Column.Gram

/-! Multiply by a conditional one-charge reading at the chosen endpoint.
This factor depends only on the exterior coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column

open LeeYang Moderate Moderate.Compare
open LayerBridge.Capacity (mean_add mean_const_mul)
open Large.Plane (magnet energy split place_first bracket_const_mul mean_visible_mul
  split_nonneg pair_nonneg)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N} {hab : a ≠ b}
  {J : E → ℝ} {g c : I → ℝ} {U : (I → Spin N) → ℝ}

def test (L : ((I → Spin N) → ℝ) → ℝ) (a b : Fin N) (i j : I) :=
  √(same L a b i j * (same L a b i j + 2*pair L b i j))

variable (h : Easy hab J g U) (u v : E → I)
include h

theorem weighted_mean_le (i j : I) :
    mean (energy a u v J g U) (fun σ => magnet a b u v J g σ j * (σ i).val a) ≤
      test (mean (energy a u v J g U)) a b i j := by
  let H := energy a u v J g U
  let F (i : I) (σ : I → Spin N) := magnet a b u v J g σ i
  let B (σ : I → Spin N) := split a b u v J g σ i j
  let K (σ : I → Spin N) := Large.Plane.pair a b u v J g σ i j
  have hm (i) : Continuous (F i) := continuous_magnet u v i
  have hb : Continuous B := continuous_split _ _ i j
  have hk : Continuous K := continuous_pair _ _ i j
  have hn (σ) : 0 ≤ B σ := split_nonneg h.bond h.field σ i j
  have hv : Large.Plane.Visible hab (F j) := by
    intro σ x
    simp only [F, magnet, Large.Plane.radius_place, Large.Plane.bracket_place]
  have he : mean H (fun σ => F j σ * F i σ) =
      mean H (fun σ => F j σ * (σ i).val a) := by
    have ht := mean_visible_mul (u := u) (v := v) (J := J) (h := g) hab h.visible h.continuous
      hv (hm j) (continuous_coord i a)
    simp only [place_first, bracket_const_mul] at ht
    exact ht
  have hc := h.continuous_energy u v
  rw [← he]
  have ht := mean_gram hc hb (B := fun σ => B σ + 2*K σ)
    (hb.add (hk.const_mul _)) ((hm j).mul (hm i)) hn
    (fun σ => add_nonneg (hn σ) (mul_nonneg zero_le_two (pair_nonneg h.bond h.field σ i j)))
    (fun σ => angular_gram h.bond h.field σ i j)
  rw [mean_add _ hb (hk.const_mul 2) hc, mean_const_mul] at ht
  unfold B K at ht
  rw [mean_split h u v, mean_pair h u v] at ht
  exact ht

theorem weighted_projection_le (hc : ∀ i, 0 ≤ c i) (j : I) :
    let H := energy a u v J g U
    mean H (fun σ => magnet a b u v J g σ j * projection c a σ) ≤
      ∑ i, c i * test (mean H) a b i j := by
  intro H
  let F (i : I) (σ : I → Spin N) := c i * (magnet a b u v J g σ j * (σ i).val a)
  have hf (i) : Continuous (F i) := continuous_const.mul
    ((continuous_magnet _ _ _).mul (continuous_coord _ _))
  have he (σ) : magnet a b u v J g σ j * projection c a σ = ∑ i, F i σ := by
    rw [projection, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp only [he]
  rw [mean_sum (h.continuous_energy u v) Finset.univ (F := F) (fun i _ => hf i)]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold F
  rw [mean_const_mul]
  exact mul_le_mul_of_nonneg_left (weighted_mean_le h u v i j) (hc i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column
end
