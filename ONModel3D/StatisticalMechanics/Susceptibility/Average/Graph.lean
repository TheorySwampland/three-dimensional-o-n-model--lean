module

public import ONModel3D.StatisticalMechanics.Susceptibility.Field
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Bound

/-! Conditioning the two distinguished components on their radii leaves the
orthogonal field visible, including a nonconstant background. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open MeasureTheory PhaseDiagram
open LeeYang (mean projection)
open FixedCenter.Large.Plane
open ExternalField.Decay (graphAction continuous_coord)
open Stiffness.Slab (profile)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {i j : Fin N} {u v : E → V} {J : E → ℝ} {f : V → ℝ} {W : V → Fin N → ℝ}

def potential (W : V → Fin N → ℝ) (σ : V → Spin N) : ℝ :=
  ∑ x, ∑ c, W x c * (σ x).val c

theorem continuous_potential (W : V → Fin N → ℝ) : Continuous (potential W) :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun c _ =>
    continuous_const.mul (continuous_coord x c)

theorem visible_potential (hij : i ≠ j) (hW : ∀ x, W x i = 0 ∧ W x j = 0) :
    Visible hij (potential W) := by
  intro σ z
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_
  by_cases hi : c = i
  · simp only [hi, (hW x).1, zero_mul]
  by_cases hj : c = j
  · simp only [hj, (hW x).2, zero_mul]
  rw [place_other hij σ z x c hi hj]

theorem graph_energy :
    graphAction u v J (W + profile i f) 0 = energy i u v J f (potential W) := by
  funext σ
  simp [graphAction, profile, energy, potential, projection, add_mul, Finset.sum_add_distrib,
    add_assoc, add_comm]

theorem disintegrate (hij : i ≠ j) (hW : ∀ x, W x i = 0 ∧ W x j = 0)
    {F : (V → Spin N) → ℝ} (hF : Continuous F) :
    mean (graphAction u v J (W + profile i f) 0)
        (fun σ => bracket i j u v J f σ (fun z => F (place hij σ z))) =
      mean (graphAction u v J (W + profile i f) 0) F := by
  rw [graph_energy]
  exact mean_bracket hij (visible_potential hij hW) (continuous_potential _) hF

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
