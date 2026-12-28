module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Values
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Pin

/-! # Conditional endpoint pair at the fully aligned magnitudes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open scoped Topology unitInterval

open LayerBridge.Twist

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T : Finset V} {a b : V} {x y X Y : E → V} {K : E → ℝ} {δ : ℝ}

private theorem scalar_pair {N A B : ℝ} (hδ : 0 ≤ δ) (hN : 0 < N) (hB : 0 < B)
    (he : A - B ≤ 2 * δ * A) :
    (N * A + -1 * (N * B)) + (-1 * (N * B) + N * A) ≤
      2 * δ * ((N * A + N * B) + (N * B + N * A)) := by
  linarith only [mul_le_mul_of_nonneg_left he hN.le, mul_nonneg hδ (mul_pos hN hB).le]

theorem collapsed_pair (hd : Disjoint S T) (ha : a ∈ S) (hb : b ∈ T)
    (hx : ∀ e, x e ∉ S ∪ T → X e = x e) (hy : ∀ e, y e ∉ S ∪ T → Y e = y e)
    (hK : 0 ≤ K)
    (hc : ∀ t : ℝ, 0 < t → Angle.cross x y K (Angle.pinField S t) (Angle.pinField T t) ≤ δ) :
    PairBound (S ∪ T) (collapse S T a b ∘ x) (collapse S T a b ∘ y)
      X Y K (eraseEnds (S ∪ T) x y K) a b (2 * δ) := by
  have hh := pin_loss hK hd hc
  obtain ⟨_, hk, hp, _⟩ := Hole.pin_profile hK hd hc
  have hδ := hp.nonneg.trans hk
  have hal : Z S T x y K true true - Z S T x y K true false ≤
      2 * δ * Z S T x y K true true := hh
  have h₁ := four_offered hd ha hb hx hy K (fun _ _ => 1)
  have h₂ := four_offered hd ha hb hx hy K (fun l r => sign l * sign r)
  have hz : Z S T x y K false false = Z S T x y K true true := Z_flip S T x y K true true
  have hz' : Z S T x y K false true = Z S T x y K true false := Z_flip S T x y K true false
  simp only [mean, offered_pair ha hb, offered_one] at h₁ h₂
  simp only [Fintype.sum_bool, sign,
    Bool.false_eq_true, ite_true, ite_false, hz, hz', one_mul, mul_one, neg_mul_neg] at h₁ h₂
  unfold PairBound mean
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 4)
  rw [mul_left_comm 4 (2 * δ), h₁, h₂]
  exact scalar_pair hδ (signCount_pos V) (Z_pos _ _ _ _ _ _ _) hal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign
end
