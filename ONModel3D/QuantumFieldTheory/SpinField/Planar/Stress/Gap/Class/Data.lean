module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Alternative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Definition

/-!
# Data from a separated point-source limit

The three sectors use different features of the known correlators.
The ordinary two-point responses supply the residual rotation tests.
A pair at a harmonic endpoint is tested in a translated punctured chart.
In the conserved sector only the two annular rotation measurements
are needed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Class

open Grading

variable {E : Type} [AddCommGroup E] [Module ℝ E] {L U : Submodule ℝ E}
    {H : ℝ → Form E} {B : Form E} {A : Action E} {x : E} {d : ℝ}
    {J : Tier.Space → Module.End ℝ E}

variable {T : Level ν z n E} {β : ℝ}

structure Data (T : Level ν z n E) (c : Part) (Δ β : ℝ) : Prop where
  residual : ∀ (x : T.upper) (d : ℝ) (m : ℕ), Tier.Aligned T.J c (x : E) →
    T.act.Primary d x → T.act.Spin m x → d ≤ 3 →
    Nonempty (Tier.Residual T.act T.upper T.J T.H m d)
  pair : ∀ (x : T.upper) (d : ℝ) (m : ℕ), Tier.Aligned T.J c (x : E) →
    T.act.Primary d x → T.act.Spin m x → Endpoint m d →
    Free.Pair ν z (T.top.left x) (T.top.right x)
      (fun j => twice ⌊(1/2 : ℝ) * n j⌋₊) (PointSource.image (1/2)) (T.H 1 x x) T.act x
  angular : ∀ x : T.upper, Tier.Aligned T.J c (x : E) →
    T.act.Primary 3 x → T.act.Spin 4 x →
    ∀ R : Tier.Residual T.act T.upper T.J T.H 4 3,
    ∀ F, Spin.Multiplet T.act (Tier.sector T.act T.upper 4 3) F →
      Spin.test F c = (x : E) → (∀ k, T.act.divergence (fun i => F i k) = 0) →
      (∀ i j k, T.residual (R.orient i (F j k)) = 0) →
      Nonempty (Angular ν z Δ β (T.top.right x) T.act (T.H 1) x.val F)

/-- A common extraction includes all polarizations needed by the
sector computations. It can be chosen before fixing a mirror height. -/
def Presents (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (c : Part) (Δ β : ℝ) : Prop :=
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ Z : Local c n, Z.Degree 3 →
    Z.Invisible ν (magneticTests z) →
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (T : Level ν z (n ∘ φ) E),
      Nonempty (Tower T) ∧ Data T c Δ β ∧ ∃ x, Label T (Z.along hφ.tendsto_atTop) x

end Class

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
