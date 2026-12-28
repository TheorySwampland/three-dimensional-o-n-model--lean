module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Weighed

/-! # The remaining two transverse signs after taking the half-turn -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ} {f g : V → V}
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {i j u v : V} {a b : V → Circle}

open Critical.AxialComparison
variable {P Q : Chart V} {l k : V → ℕ}

theorem mixed (hd : Disjoint S T) (hJ : 0 ≤ J)
    {δ : ℝ} (h : Orbit S T (graphWeight x y J) δ)
    (hi : i ∈ S) (hj : j ∈ T)
    (hf : ∀ w ∈ S, f w ∈ S) (hg : ∀ w ∈ T, g w ∈ T) (a b : V → Circle) :
    let W := graphWeight x y J
    |∑ r : V → Bool, ∑ s : V → Bool,
      sign (r i) * sign (s j) * even S T W (orient f a r) (orient g b s)| ≤
      δ^2 * ∑ r, ∑ s, even S T W (orient f a r) (orient g b s) := by
  intro W
  have ht := mixed_raw hd hJ h hi hj hi hj hf hg a b
  rw [marked_assignments x y J hd hi hj hf hg a b
    (pinned_pair hi hj) (pinned_pair hi hj) (by norm_num) (both_signs i i)
      (both_signs j j) (fun r s p q => by
        simp only [pairLabel_eval,merge,ite_eq_left hi,ite_eq_right (Finset.disjoint_left.mp hd.symm hj)]
        ring)] at ht
  simpa only [signedMass,parity_one,face,spin_one] using ht

theorem weighed (δ : ℝ) : Weighed δ := by
  intro V E _ _ _ S T x y J f g i j hd hs hJ hor _ hps hpt hf hg hi hj a b
  exact ⟨signed hd hs hJ (sq_nonneg δ) hor.rotate ⟨i,hi⟩ ⟨j,hj⟩ hps hpt hf hg a b,
    mixed hd (outside_nonneg _ x y hJ) (strip_orbit hd hs hor) hi hj hf hg a b⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
