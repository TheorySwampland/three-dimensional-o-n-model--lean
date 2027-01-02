module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Truncation.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Truncation.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Truncation.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Tangent.Agree

/-! A single finite annular measurement on the original chart carries the two local readings, both test estimates and their common vacuum response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation

open Filter Real Set Metric
open Refined.Dyadic (step)
open Boost.Collar (gap)
open scoped Topology

variable {L b r t A P Z : ℝ} {j : ℕ}

open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Surface (State)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω y : H} {f : H → ℝ}
    {s κ δ i o : ℝ} {c : ℂ}

local notation "W" => placed (planeNet G.net) s

def F (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (c : ℂ) (b i o : ℝ) (f : H → ℝ) (x : H) :=
  Window.rear M x Ω c b i o + f x

def J (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (c : ℂ) (b i o : ℝ) (f : H → ℝ) (x : H) :=
  Window.front M x Ω c b i o + f x

structure Data (G : Ground H) (y : H) (s κ t : ℝ) (c : ℂ) (b : ℝ) (j : ℕ)
    (L i o : ℝ) (f : H → ℝ) (P : ℝ) : Prop where
  positive : 0 ≤ L
  range : radius L ∈ Ioo (0:ℝ) 1
  inner : 1-Boost.Collar.gap L ≤ radius L
  outer : 1/radius L ≤ 1+Boost.Collar.gap L
  square : (radius L*radius L)⁻¹ ≤ 1+Boost.Collar.gap L
  separation : 128*step t (level L) ≤ b-b*radius L
  refined : level L + 7 ≤ j * level L
  pair : Pair (placed (planeNet G.net) s) κ c b (step t (level L)) i o
  frontFace : Survey.Face G y s κ c b (step t (level L)) i o (step t (j*level L))
    (placed (planeNet G.net) s (ball c (b/radius L))) f
  rearFace : Survey.Face G y s κ c b (step t (level L)) i o (step t (j*level L))
    (placed (planeNet G.net) s (ball c (b*radius L))).commutant f
  frontTest : Fast.Test (placed (planeNet G.net) s (ball c (b/radius L))) G.vacuum
    (J (placed (planeNet G.net) s) G.vacuum c b i o f) P 31
  rearTest : Fast.Test (placed (planeNet G.net) s (ball c (b*radius L))).commutant G.vacuum
    (F (placed (planeNet G.net) s) G.vacuum c b i o f) P 31
  small : Cyclic (placed (planeNet G.net) s (ball c (b*radius L))) G.vacuum
  smallDual : Cyclic (placed (planeNet G.net) s (ball c (b*radius L))).commutant G.vacuum
  large : Cyclic (placed (planeNet G.net) s (ball c (b/radius L))) G.vacuum
  largeDual : Cyclic (placed (planeNet G.net) s (ball c (b/radius L))).commutant G.vacuum
  same : ∀ z, Tangent.Both (placed (planeNet G.net) s (ball c (b*radius L)))
    (placed (planeNet G.net) s (ball c (b/radius L))) z G.vacuum →
    Echo.value (F (placed (planeNet G.net) s) G.vacuum c b i o f) G.vacuum z =
    Echo.value (J (placed (planeNet G.net) s) G.vacuum c b i o f) G.vacuum z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation
end
