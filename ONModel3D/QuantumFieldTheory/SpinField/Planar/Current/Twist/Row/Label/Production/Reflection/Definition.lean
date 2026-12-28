module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Word.Copy

/-! The local price for the two copies and its consequence
for words with a single unselected pair of ordinary endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production

open MeasureTheory NonGaussian
open NonGaussian.Threshold (axial)
open NonGaussian.Relative.Weak (State)
open NonGaussian.Dipole.Label (Far)
open NonGaussian.NearLeg.Label (rate)
open Moment (leftWord Outside)

namespace Reflection

def Doubled (ν : ProbabilityMeasure (SpinConfiguration 2)) (J : State)
    (D : Finset Site) (m r s : ℕ) (B g C : ℝ) : Prop :=
  ∀ {X Y P N T : List Site} {a d : Site} {W : ℝ},
    Moment.Pattern X Y T a d r s → (P++N).Perm (a::d::T) →
    X.length + Y.length ≤ m → T.length ≤ 2 →
    2*X.length + P.length = 2*Y.length + N.length →
    g ≤ W → twoPoint ν (d-a) ≤ W → (∀ z ∈ X++Y++P++N, z ∈ D) →
      J.read (leftWord X Y P N) ≤
        C * (B^(X.length+Y.length) * (W * (rate ν r)^T.length))

end Reflection

def Reflected (ν : ProbabilityMeasure (SpinConfiguration 2)) (G : State)
    (D : Finset Site) (m s : ℕ) (B g C : ℝ) : Prop :=
  ∀ {X Y U A E J F W M V N : List Site} {H : ℝ},
    (X++Y++U).Pairwise (Far s) → Outside ν g s (X++Y++U) W N H →
    X.length+Y.length ≤ m → X.length = Y.length+1 →
    X.Perm (A++E) → U.Perm (J++F) → W.Perm (M++V) →
    A.length+J.length+M.length = 2 → (∀ z ∈ X++Y++U++W++N, z ∈ D) →
    G.read (leftWord E Y (A++V) (J++N)) ≤
      C * B^(E.length+Y.length) * g^(1+V.length) * (if M=[] then H else 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production
end
