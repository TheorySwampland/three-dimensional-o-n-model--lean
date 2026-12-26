module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Action
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Positive
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Spread
import Mathlib.Tactic

/-! The conditional first moment dominates the squared hidden coordinate
in positive field. This controls the visible derivatives in the full gradient form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost

open FixedCenter.Large
open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible outside ev_add ev_mul ev_X continuous_ev evC evC_apply visible_pderiv)
open FixedCenter.Large.Sign (averageC flip hidden_flip switch hiddenPoly ev_hiddenPoly loadPoly ev_loadPoly energy load
  hidden toggle toggle_hidden energy_toggle_le blind_ev reading reading_spread spread
  continuous_load continuous_energy radialForm exists_pos_le integrable_of_continuous
  integrable_reading abs_hidden_le)
open QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign (mass mass_eq first first_ge continuous_first first_spread)

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a : Fin N} {V : Poly I N}
  {A : I → I → ℝ} {c : I → ℝ}

theorem integral_action (hV : V ∈ visible I a a) (i : I) {p : Poly I N} (hp : p ∈ visible I a a) :
    ∫ σ, ev (X (i, a) * p) σ * Real.exp (ev (hiddenPoly a A + loadPoly a c + V) σ) ∂prior I N =
      reading a V (first A c i) p := by
  have h1 : first A c i = spread fun y => y i * Real.exp (energy A y + load c y) :=
    funext (first_spread A c i)
  have h2 : Continuous fun y : I → ℝ => y i * Real.exp (energy A y + load c y) :=
    (continuous_apply i).mul ((continuous_energy A).add (continuous_load c)).rexp
  rw [h1, reading_spread hV hp h2, reading]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [ev_add, ev_mul, ev_X, ev_hiddenPoly, ev_loadPoly, Real.exp_add, FixedCenter.Large.Sign.hidden]
  ring

theorem coercive_action (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i, 0 < c i) (hV : V ∈ visible I a a) :
    Coercive a (hiddenPoly a A + loadPoly a c + V) := by
  obtain ⟨r, hr, hr'⟩ := exists_pos_le (continuous_ev V).rexp fun _ => Real.exp_pos _
  obtain ⟨δ, hδ, hδ'⟩ := first_ge hs hA hc
  refine ⟨δ * r, mul_pos hδ hr, fun φ hφ => ?_⟩
  rw [radialForm, form, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_action hV i (mul_mem (visible_pderiv hφ _) (visible_pderiv hφ _)), reading,
    ← integral_const_mul]
  have cx : Continuous fun σ : I → Spin N => (σ i).val a :=
    (continuous_ev (X (i, a))).congr fun σ => ev_X _ σ
  refine integral_mono ((integrable_of_continuous ((cx.pow 2).mul
    ((continuous_ev _).pow 2))).const_mul _) (integrable_reading V _ (continuous_first i))
      fun σ => ?_
  have h3 := hδ' i (hidden a σ) (abs_hidden_le σ)
  simp only [ev_mul]
  calc δ * r * ((σ i).val a ^ 2 * ev (pderiv (i, k) φ) σ ^ 2)
      = r * (δ * (σ i).val a ^ 2 * ev (pderiv (i, k) φ) σ ^ 2) := by ring
    _ ≤ Real.exp (ev V σ) *
          (δ * (σ i).val a ^ 2 * ev (pderiv (i, k) φ) σ ^ 2) :=
        mul_le_mul_of_nonneg_right (hr' σ) (by positivity)
    _ = δ * (σ i).val a ^ 2 *
          (ev (pderiv (i, k) φ) σ ^ 2 * Real.exp (ev V σ)) := by ring
    _ ≤ first A c i (hidden a σ) * (ev (pderiv (i, k) φ) σ ^ 2 * Real.exp (ev V σ)) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

theorem average_action (hV : V ∈ visible I a a) (σ : I → Spin N) :
    averageC a (Projection.weight (hiddenPoly a A + loadPoly a c + V)) σ =
      mass A c (hidden a σ) * Real.exp (ev V σ) := by
  change (Fintype.card (I → ℤˣ) : ℝ)⁻¹ * ∑ ε : I → ℤˣ,
    Real.exp (ev (hiddenPoly a A + loadPoly a c + V) (flip a ε σ)) = _
  have h (ε : I → ℤˣ) : Real.exp (ev (hiddenPoly a A + loadPoly a c + V) (flip a ε σ)) =
      Real.exp (energy A (switch ε (hidden a σ)) + load c (switch ε (hidden a σ))) *
        Real.exp (ev V σ) := by
    rw [ev_add, ev_add, ev_hiddenPoly, ev_loadPoly, hidden_flip, blind_ev hV ε σ, Real.exp_add]
  simp only [h, ← Finset.sum_mul, mass_eq, spread, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost
end
