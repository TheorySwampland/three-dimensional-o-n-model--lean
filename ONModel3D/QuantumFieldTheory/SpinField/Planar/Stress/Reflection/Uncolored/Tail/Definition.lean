module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.SignBlock

/-!
# Remaining amplitudes and terminal signs

At sites of `M` the signs are free. The complementary signs are given
by a fixed table. The unused signs in the sum give the same multiplicity
in both partitions defining the loss.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Tail

open Critical.AxialComparison
open scoped unitInterval

variable {V E : Type} [DecidableEq V]

def put (M : Finset V) (b u : V → I) (v : V) : I :=
  if v ∈ M then u v else b v

def signPut (M : Finset V) (τ c : V → Bool) (v : V) : Bool :=
  if v ∈ M then c v else τ v

variable [Fintype V] [Fintype E]

def pinZ (x y : E → V) (K : E → ℝ) (M : Finset V) (u : V → I) (τ : V → Bool) : ℝ :=
  ∑ c : V → Bool, signWeight x y K u (signPut M τ c)

def loss (x y : E → V) (K : E → ℝ) (M T : Finset V) (u : V → I) : ℝ :=
  1 - pinZ x y K M u (fun v => decide (v ∈ T)) / pinZ x y K M u (fun _ => false)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Tail
end
