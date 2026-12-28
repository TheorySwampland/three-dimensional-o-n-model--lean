module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Assignment

/-! # The unmarked sums at equal and perpendicular axes -/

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

def face (S T : Finset V) (W : (V → Circle) → ℝ) (f g : V → V)
    (a b : V → Circle) (z : Circle) :=
  ∑ r, ∑ s, even S T W (orient f a r) (spin z (orient g b s))

theorem parity_one (S T : Finset V) (W : (V → Circle) → ℝ) (a b : V → Circle) :
    parity S T W 1 a b = even S T W a b := by
  rw [parity,one_mul,even_eq]

omit [Fintype V] [DecidableEq V] in
theorem spin_one (a : V → Circle) : spin 1 a = a := funext fun _ => one_mul _

omit [Fintype V] [DecidableEq V] in
theorem transform_one (i : V) : Transform 1 i (fun _ _ => 1) (fun _ => 1) := by
  intro r s
  simp [factorSign]

theorem normal_mass (x y : E → V) (J : E → ℝ) (hd : Disjoint S T)
    (hi : i ∈ S) (hj : j ∈ T)
    (hf : ∀ k ∈ S, f k ∈ S) (hg : ∀ k ∈ T, g k ∈ T) (a b : V → Circle) :
    marked S T x y J (Chart.normal i f a) (Chart.normal j g b) 0 0 =
      face S T (graphWeight x y J) f g a b 1 := by
  apply mul_left_cancel₀ (signCount_pos V).ne'
  rw [marked_split x y J hd (Chart.normal_supported hi hf _) (Chart.normal_supported hj hg _)
    (on_zero _) (on_zero _)]
  simpa only [monomial_zero,one_mul,Chart.normal,parity_one,spin_one,face] using
    assignments S T x y J (by norm_num) (transform_one i) (transform_one j) f g a b 1

theorem crossed_mass (x y : E → V) (J : E → ℝ) (hd : Disjoint S T)
    (hi : i ∈ S) (hj : j ∈ T)
    (hf : ∀ k ∈ S, f k ∈ S) (hg : ∀ k ∈ T, g k ∈ T) (a b : V → Circle) :
    marked S T x y J (Chart.normal i f a) (Chart.crossed j g b) 0 0 =
      face S T (graphWeight x y J) f g a b quarter⁻¹ := by
  apply mul_left_cancel₀ (signCount_pos V).ne'
  rw [marked_split x y J hd (Chart.normal_supported hi hf _) (Chart.crossed_supported hj hg _)
    (on_zero _) (on_zero _)]
  refine Eq.trans ?_ (Eq.trans (assignments S T x y J (by norm_num) (transform_one i)
    (transform_one j) f g a b quarter⁻¹) ?_)
  · simp only [monomial_zero,one_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [one_mul,parity_one,face]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
