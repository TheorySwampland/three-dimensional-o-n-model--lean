module

public import ONModel3D.QuantumFieldTheory.Infrastructure.CFT.CurrentStressCorrelation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.LocalTensor

/-! The physical joint target for XY. The choice of one family precedes
all tests of the two Ward identities. See X627, X793 and X802. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Theory.Symmetry
open MeasureTheory

/-- A spin polarization, the angular current, or the stress tensor. -/
abbrev Label : Type := CurrentStressLabel 2 Current.SpinVector Unit

/-- A single mixed family, including words with both currents and stress tensors. -/
abbrev Mixed : Type := CurrentStressKernel 2 Current.SpinVector Unit

/-- Restrict the joint family to the real spin basis and the stress tensor. -/
def stress (G : Mixed) : ScalarStressKernel 2 (Fin 2) :=
  CurrentStressKernel.stress G (fun i => Pi.single i 1)

/-- A Cartesian component of the angular current. -/
def current (i : Fin 3) : Label := .inl (Current.vector i)

/-- The current and the stress are neutral under the connected rotations.
Internal reflections act on the current by the determinant. -/
def internal (U : Matrix (Fin 2) (Fin 2) ℝ) : Label → Label :=
  Sum.map (Current.internal U) id

/-- Infinitesimal rotation of a polarized field insertion. -/
def vary : Label → Label
  | .inl a => .inl (Current.vary a)
  | .inr _ => .inr 0

/-- The same lattice sample yields the spins, oriented bonds and
a fixed finite-range stress tensor. -/
def observable (z : Spacing → Spacing) (U : LocalTensor) : LatticeObservable Label
  | a, .inl l, p, σ => Current.observable z a l p σ
  | a, .inr Q, p, σ => tensorValue U a Q p σ

/-- Joint Euclidean theory in Ward units. Both flux identities apply to
mixed words, even with spectators of the other kind. The two pure
restrictions are read from the same G. -/
structure IsJointLimit (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (K : Kernel 2) (Δ Cj Ct : ℝ)
    (U : LocalTensor) (G : Mixed) : Prop where
  observable : IsLocalTensor ν U
  magnetic : ∀ n l (x : Config 2 n), Function.Injective x →
    G n (fun i => .inl (Current.spin (l i))) x = K n l x
  conformal : CurrentStressKernel.IsConformal G (fun _ => Δ)
  linear : ∀ n l (x : Config 2 n), Function.Injective x → ∀ i : Fin n,
    IsLinearMap ℝ (fun v : Current.SpinVector => G n (Function.update l i (.inl (.inl v))) x)
  orthogonal : ∀ n l (x : Config 2 n), Function.Injective x →
    ∀ R : Matrix (Fin 2) (Fin 2) ℝ, R.transpose * R = 1 →
      G n (internal R ∘ l) x = G n l x
  current : Current.IsCurrentKernel K Δ Cj (CurrentStressKernel.currents G)
  stress : HasStressCoefficient (Joint.stress G) Ct
  charge : HasInternalWardIdentity G (fun _ : Unit => Joint.current) (fun _ => vary)
  lattice : HasLatticeCorrelations ν (Joint.observable z U) G

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
