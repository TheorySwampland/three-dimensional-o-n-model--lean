module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Transform

/-! # One marked color costs the odd angular variation -/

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

variable {ε : ℝ} {A B : (V → Bool) → (V → Bool) → ℝ} {α β : (V → Bool) → ℝ}

variable {δ : ℝ}

theorem Orbit.odd_signedMass (h : Orbit S T (graphWeight x y J) δ)
    (f g : V → V) (a b : V → Circle)
    (ha : ∀ r, |α r| = 1) (hb : ∀ r, |β r| = 1) :
    |signedMass S T (graphWeight x y J) f g a b (-1) α β| ≤
      δ * face S T (graphWeight x y J) f g a b 1 := by
  simp only [signedMass,face,spin_one,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_mul,abs_mul,ha,hb,mul_one,one_mul,parity,neg_one_mul,← sub_eq_add_neg,abs_div,
    abs_of_pos (zero_lt_two : (0:ℝ) < 2),div_le_iff₀ zero_lt_two]
  exact (h.odd _ _).trans_eq (by ring)

theorem pinned_pair {S T : Finset V} (hi : i ∈ S) (hj : j ∈ T) :
    OnPins (S ∪ T) (pairLabel i j) :=
  on_pair (Finset.mem_union_left _ hi) (Finset.mem_union_right _ hj)

theorem odd_horizontal (hd : Disjoint S T) (h : Orbit S T (graphWeight x y J) δ)
    (hi : i ∈ S) (hj : j ∈ T)
    (hf : ∀ w ∈ S, f w ∈ S) (hg : ∀ w ∈ T, g w ∈ T) (a b : V → Circle) :
    |marked S T x y J (Chart.normal i f a) (Chart.normal j g b) (pairLabel i j) 0| ≤
      δ * face S T (graphWeight x y J) f g a b 1 := by
  rw [marked_assignments x y J hd hi hj hf hg a b (pinned_pair hi hj) (on_zero _)
    (by norm_num) (first_sign i) (first_sign j) (fun r s p q => by
      simp only [pairLabel_eval,monomial_zero,mul_one,merge,ite_eq_left hi,
        ite_eq_right (Finset.disjoint_left.mp hd.symm hj)])]
  exact h.odd_signedMass f g a b (fun _ => abs_one) (fun _ => abs_one)

theorem odd_vertical (hd : Disjoint S T) (h : Orbit S T (graphWeight x y J) δ)
    (hi : i ∈ S) (hj : j ∈ T) (hu : u ∈ S) (hv : v ∈ T)
    (hf : ∀ w ∈ S, f w ∈ S) (hg : ∀ w ∈ T, g w ∈ T) (a b : V → Circle) :
    |marked S T x y J (Chart.normal i f a) (Chart.normal j g b) 0 (pairLabel u v)| ≤
      δ * face S T (graphWeight x y J) f g a b 1 := by
  rw [marked_assignments x y J hd hi hj hf hg a b (on_zero _) (pinned_pair hu hv)
    (by norm_num) (second_sign i u) (second_sign j v) (fun r s p q => by
      simp only [pairLabel_eval,monomial_zero,one_mul,merge,ite_eq_left hu,
        ite_eq_right (Finset.disjoint_left.mp hd.symm hv)])]
  exact h.odd_signedMass f g a b (fun r => by cases r u <;> simp [sign])
    (fun r => by cases r v <;> simp [sign])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
