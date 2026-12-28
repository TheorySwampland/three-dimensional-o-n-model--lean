module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Moment control for a translated fine-cell residual after
renormalizing its coefficient to the scale of the coarse box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics PhaseDiagram
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
open NonGaussian.Threshold (axial axial_pos)
local notation "Ω" => SpinConfiguration 2

def allowance (T C R V : ℝ) := T * (4 * (1 + R^2 * (2 * (C * V^2))))

variable {ν μ π : State} {x : Site} {l b : ℕ} {α C R a V T z c : ℝ}
    {w : Site → ℝ} {F : Fin 2 → Ω → ℝ}

theorem residual_size (g : Growth ν α C) (hl : 1 ≤ l)
    (hμ : FreeExterior μ (move x (box l))) (hπ : FreeExterior π (move x (box l)))
    (hv : Profile ν l a V w) (hf : VectorTest (box l) F)
    (hb : ∀ j σ, |F j σ| ≤ 1) (hc : |c| ≤ R)
    (hz : z^2 ≤ T * (axial ν l / axial ν (b*l))) (j : Fin 2) :
    Size μ π (place x z (residual F (Match.magnetic (box l) w) c) j)
      (scale ν l b (allowance T C R V)) := by
  have hC := g.constant_pos
  have h₁ := Size.bounded μ π (fun σ => hb j (shift x σ))
  have h₂ := size_shift g.free hμ hπ (hv.variance_le g hl) j
  have hh := h₁.sub h₂ ((hf.continuous j).comp (continuous_shift x))
    (((VectorTest.magnetic (box l) w).continuous j).comp (continuous_shift x)) c
  refine hh.mul z ?_
  have hsq : c^2 ≤ R^2 := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hc 2)
  have hv' := mul_le_mul_of_nonneg_right hsq h₂.nonneg
  have hu : 4*(1+c^2*(2*(C*V^2))) ≤ 4*(1+R^2*(2*(C*V^2))) := by
    linarith only [hv']
  refine (mul_le_mul hz hu hh.nonneg ((sq_nonneg z).trans hz)).trans_eq ?_
  unfold scale allowance
  ring

theorem Rates.residual_graph {m u : ℕ} {K A B M : ℝ} (r : Rates ν K A B)
    (g : Growth ν α C) (hl : 1 ≤ l) (hu : threshold C K ≤ u)
    (hm : 1 ≤ M) (hπ : FreeExterior π (move x (box (128*(u*l)))))
    (hd : Collar.Dominates π (Collar.localLaw x (u*l)) (move x (box (32*(u*l)))) M)
    (hv : Profile ν l a V w) (hf : VectorTest (box l) F)
    (hb : ∀ j σ, |F j σ| ≤ 1) (hc : |c| ≤ R)
    (hz : z^2 ≤ T * (axial ν l / axial ν (m*l))) :
    Graph ν π x l (u*l) K (M*(A*C^3)) (M*Collar.predictionFactor C B K (Collar.expansion C K))
      (place x z (residual F (Match.magnetic (box l) w) c)) (scale ν l m (allowance T C R V)) := by
  have he := (wide hl hu).1
  have h₁ := Nat.le_mul_of_pos_left l (Collar.expansion_pos g.constant r.constant)
  have h₂ : move x (box l) ⊆ move x (box (128*(u*l))) := cube_inside x (by omega)
  exact r.graph g hl hu hm hπ hd (residual_size g hl (.finite h₂ XY.aligned) (hπ.mono h₂)
    hv hf hb hc hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
