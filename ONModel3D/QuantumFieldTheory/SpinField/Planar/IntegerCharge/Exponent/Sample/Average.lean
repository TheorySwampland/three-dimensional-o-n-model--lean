module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Definition

/-! Average one pair at a time. A triangle attached to either remote
label transfers the self-pair of the first test to a mixed pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

open NonGaussian Scaling.Collision Split

def mix (P : Finset Site) (f : Weights) (H : Site → Site → ℝ) : ℝ :=
  ∑ u ∈ P, ∑ v ∈ P, f 0 u * f 1 v * H u v

def Uniform (P : Finset Site) (H : Site → Site → ℝ) :=
  ∑ u ∈ P, ∑ v ∈ P, H u v

def Control (P : Finset Site) (H : Site → Site → ℝ) (K : ℝ) : Prop :=
  (∀ u v, 0 ≤ H u v) ∧ (∀ u v, H u v = H v u) ∧
  ∀ u ∈ P, ∀ v ∈ P, ∀ w ∈ P, H u v ≤ K * (H u w + H v w)

def gain (c K : ℝ) := c^2 / (2*343*K)

theorem reading_eq (ν : State) (P Q : Finset Site) (f g : Weights) :
    reading ν P Q f g = mix Q g (fun x t => mix P f (U ν x t)) := by
  simp only [reading, mix, Finset.mul_sum, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample
end
