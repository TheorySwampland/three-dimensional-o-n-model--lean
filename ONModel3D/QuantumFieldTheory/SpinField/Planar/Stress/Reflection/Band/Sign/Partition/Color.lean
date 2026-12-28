module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Partition.Network
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Partition.Rate

/-! # Color factorization of the sign partition and its pair insertion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign.Partition

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open Band.Path
open Classical

variable {Ω S T : Finset Site} {p : Node Ω → ℝ} {a b : ↥Ω}

def color (M : Model Ω S T) (q : ↥Ω → ℝ) (u : Pattern 2 Ω) (i : Fin 2) (τ : ↥Ω → Bool) : ℝ :=
  signWeight (M.start i) (M.stop i) (M.coupling q i) (Model.amplitude S T i u) τ

theorem colors (F : Fin 2 → (↥Ω → Bool) → ℝ) :
    (∑ τ : Node Ω → Bool, ∏ i, F i (fun x => τ (i,x))) = ∏ i, ∑ ω, F i ω := by
  rw [Fintype.prod_sum (κ := fun _ => ↥Ω → Bool)]
  exact Fintype.sum_equiv (Equiv.curry (Fin 2) ↥Ω Bool) _ _ fun _ => rfl

theorem factor_eq (M : Model Ω S T) (hp : Legal S T p) (u : Pattern 2 Ω)
    (τ : Node Ω → Bool) :
    factor (graph M) ((graph M).rates (rate M) (input S T p u)) τ =
      ∏ i, color (reduced M hp) (common S T p) u i (fun x => τ (i,x)) := by
  rw [factor, Fintype.sum_prod_type, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [color, signWeight_eq, boltzmann]
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  rw [rates_eq M hp, sign_bond]
  rfl

theorem color_free (M : Model Ω S T) (q : ↥Ω → ℝ) (u : Pattern 2 Ω) :
    (∑ τ : Node Ω → Bool, ∏ i, color M q u i (fun x => τ (i,x))) = M.partition q u := by
  rw [colors]
  exact Finset.prod_congr rfl fun _ _ => sum_signWeight _ _ _ _

theorem endpoint_term {x : ↥Ω} (hx : x.val ∈ S ∪ T) (i : Fin 2)
    (u : Pattern 2 Ω) (ω : ↥Ω → Bool) :
    signedCoordinate (Model.amplitude S T i u) ω x = sign (ω x) := by
  simp [signedCoordinate, radius, Model.amplitude, hx]

theorem color_sum (M : Model Ω S T) (q : ↥Ω → ℝ) (u : Pattern 2 Ω) (i k : Fin 2)
    (ha : a.val ∈ S) (hb : b.val ∈ T) :
    (∑ ω, color M q u k ω * (if k = i then sign (ω a) * sign (ω b) else 1)) =
      signPartition (M.start k) (M.stop k) (M.coupling q k) (Model.amplitude S T k u) *
      (if k = i then M.pair q i a b u else 1) := by
  by_cases hk : k = i
  · subst k
    rw [ite_eq_left rfl, mul_comm]
    simp only [ite_true]
    unfold Model.pair
    rw [← sum_signReading]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      endpoint_term (Finset.mem_union_left T ha), endpoint_term (Finset.mem_union_right S hb)]
    exact mul_comm _ _
  · simp only [ite_eq_right hk, mul_one, color, sum_signWeight]

theorem color_pair (M : Model Ω S T) (q : ↥Ω → ℝ) (u : Pattern 2 Ω) (i : Fin 2)
    (ha : a.val ∈ S) (hb : b.val ∈ T) :
    (∑ τ : Node Ω → Bool, (∏ k, color M q u k (fun x => τ (k,x))) *
      (sign (τ (i,a)) * sign (τ (i,b)))) = M.partition q u * M.pair q i a b u := by
  have he := colors (Ω := Ω) (fun k ω => color M q u k ω *
    if k = i then sign (ω a) * sign (ω b) else 1)
  simpa only [color_sum M q u i _ ha hb, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true, Model.partition] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign.Partition
end
