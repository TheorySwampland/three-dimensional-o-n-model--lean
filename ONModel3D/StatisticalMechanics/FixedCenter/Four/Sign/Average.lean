module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Angular
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked.Ward
import Mathlib.Tactic

/-! Average the affine bound over all coordinates outside the plane.
The two exponential tests become ordinary tests under the original law. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign

open LeeYang Moderate.Compare
open LayerBridge.Capacity (mean_add mean_const mean_const_mul mean_mono)
open Large.Plane (energy magnet bracket place mean_bracket continuous_bracket continuous_place)
open Column (mag)

variable {V E : Type} [Fintype V] [Fintype E] {N : ℕ+} {a b : Fin N} {hab : a ≠ b}
  {J : E → ℝ} {g c : V → ℝ} {U H F G : (V → Spin N) → ℝ}

omit [Fintype V] in
theorem continuous_price (R K : ℝ) (hF : Continuous F) (hG : Continuous G) :
    Continuous fun σ => price R K (F σ) (G σ) :=
  continuous_const.mul ((continuous_const.mul (continuous_const.add hF)).add
    (continuous_const.mul hG))

theorem mean_price (R K : ℝ) (hH : Continuous H) (hF : Continuous F) (hG : Continuous G) :
    mean H (fun σ => price R K (F σ) (G σ)) = price R K (mean H F) (mean H G) := by
  have h1 : Continuous fun σ => 8 * (K + 1) ^ 2 * (Real.exp (-K) + F σ) :=
    continuous_const.mul (continuous_const.add hF)
  have h2 : Continuous fun σ => 32 * Real.exp (-K) * (K + 1) * G σ := continuous_const.mul hG
  unfold price
  rw [mean_const_mul, mean_add _ h1 h2 hH, mean_const_mul,
    mean_add _ continuous_const hF hH, mean_const hH, mean_const_mul]

variable (h : Easy hab J g U) (u v : E → V)
include h

theorem raw (hc : ∀ i, 0 ≤ c i) (j : V) {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K) :
    let L := mean (energy a u v J g U)
    ∑ i, c i * triple L a b i j ≤
      price R K (mag L a j) (L (fun σ => tail R (projection c a σ))) := by
  intro L
  let H := energy a u v J g U
  let F (σ : V → Spin N) := magnet a b u v J g σ j
  let G (σ : V → Spin N) :=
    bracket a b u v J g σ fun x => tail R (projection c a (place hab σ x))
  let D (i : V) (σ : V → Spin N) := c i * Large.Plane.triple a b u v J g σ i i j
  have hH := h.continuous_energy u v
  have hF : Continuous F := continuous_magnet _ _ _
  have ht : Continuous (fun σ => tail R (projection c a σ)) :=
    (continuous_tail R).comp (continuous_projection c a)
  have hG : Continuous G := continuous_bracket
    (F := fun σ x => tail R (projection c a (place hab σ x))) (ht.comp (continuous_place hab))
  have hD (i) : Continuous (D i) := continuous_const.mul (Marked.continuous_triple _ _ _ _)
  have hu := mean_mono hH (F := fun σ => ∑ i, D i σ)
    (continuous_finsetSum _ (fun i _ => hD i)) (continuous_price R K hF hG)
    (fun σ => angular_column u v h.bond h.field σ hab hc j hR hK)
  rw [mean_sum hH _ (F := D) (fun i _ => hD i), mean_price _ _ hH hF hG] at hu
  unfold D F G at hu
  rw [mean_magnet h, mean_bracket hab h.visible h.continuous ht] at hu
  simp only [mean_const_mul, Marked.mean_triple h] at hu
  exact hu

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign
