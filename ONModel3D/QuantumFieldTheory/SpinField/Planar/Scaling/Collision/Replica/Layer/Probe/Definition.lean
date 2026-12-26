module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Expansion

/-! A probe region is separated from all rings and all old labels.
Its points need not be separated from each other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open Free (Dose Legs edge)

variable {K : Type}

structure Test (ν : State) (f : K → Dose) (A : ℝ) (B : K → ℝ)
    (a b : Site → ℝ) (P N : Legs) (D : Set Site) (r : ℝ) : Prop extends Access ν f A B a b P N where
  hr : 0 < r
  a_le : ∀ i ∈ D, a i ≤ r
  b_le : ∀ i ∈ D, b i ≤ r
  zero : ∀ i ∈ D, ∀ j, f j i = 0
  out : ∀ i ∈ D, ∀ j x, f j x ≠ 0 → edge ν i x ≤ a i * B j / 4
  back : ∀ i ∈ D, ∀ j x, f j x ≠ 0 → edge ν i x ≤ b i * A / 4
  source : ∀ x ∈ P, ∀ i ∈ D, edge ν x.2 i ≤ a x.2 * b i / 4
  target : ∀ y ∈ N, ∀ i ∈ D, edge ν i y.2 ≤ a i * b y.2 / 4

def measure (ν : State) (f : K → Dose) (s : Finset K) (P N : Legs) (F : Sample Site → ℝ) :=
  Free.insert ν (total f s) P N F / vacuum ν f s

def testCost (T : ℝ) (P N : Legs) (a b : Site → ℝ) :=
  Real.exp (4 * cap T ^ 2) * Probe.fee (P.length + N.length) *
    (growth (cap T) ^ (P.length + N.length) * Probe.load a b P N)

def testUnit (T r : ℝ) := growth (cap T) * r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer
end
