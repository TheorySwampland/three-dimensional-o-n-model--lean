module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Exponential
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Unique
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianTensor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Component
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Parity

/-! Even compact magnetic moments determine any two variable-temperature
laws. For a dilated law the tests can be made on two meshes in the
same row, before taking the magnetic limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory Set StatisticalMechanics.PhaseDiagram
open FirstZero.Ball (RealWord)
open FirstZero.Identify (integrable_eval law_eq)
open OrderedPhase.Flat (mixedMoment_component)
open Length (Band)
open scoped Topology

variable {S : LatticeFamily} {P Q : FieldLaw 2}
    {a z a' z' : ℕ → Spacing} {b b' : ℕ → Band}

def EvenTests (P Q : FieldLaw 2) : Prop :=
  ∀ n : ℕ, 0 < n → Even n → ∀ (l : Fin n → Fin 2) (f : Fin n → RealTest),
    (∀ i, HasCompactSupport ⇑(f i)) → RealWord P l f = RealWord Q l f

theorem EvenTests.eq (hh : EvenTests P Q) (hS : IsRawField S)
    (h : Realization S b a z P) (h' : Realization S b' a' z' Q) : P = Q := by
  refine law_eq ?_ (integrable_eval (h.regularLaw hS)) (integrable_eval (h'.regularLaw hS))
  intro f hf n
  suffices mixedMoment P (fun _ : Fin n => f) = mixedMoment Q (fun _ : Fin n => f) by
    simpa only [mixedMoment,Fin.prod_const] using this
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mixedMoment]
  rcases Nat.even_or_odd n with he | ho
  · rw [mixedMoment_component (fun _ _ => (h.field.2 n _).1),
      mixedMoment_component (fun _ _ => (h'.field.2 n _).1)]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact hh n hn he l (fun i => projectTest (l i) f) (fun _ => hasCompactSupport_projectTest hf _)
  rw [Stress.Color.odd_moment (h.orthogonal hS) _ ho,
    Stress.Color.odd_moment (h'.orthogonal hS) _ ho]

def observation (S : LatticeFamily) (β : Band) (a z : Spacing) {n : ℕ}
    (l : Fin n → Fin 2) (f : Fin n → RealTest) :=
  RealWord (law (XY.freeState β) S (fun _ => z) a) l f

def Match (S : LatticeFamily) (b : ℕ → Band) (a z a' z' : ℕ → Spacing) : Prop :=
  ∀ n : ℕ, 0 < n → Even n → ∀ (l : Fin n → Fin 2) (f : Fin n → RealTest),
    (∀ i, HasCompactSupport ⇑(f i)) →
      Tendsto (fun j => observation S (b j) (a j) (z j) l f -
        observation S (b j) (a' j) (z' j) l f) atTop (𝓝 0)

theorem Match.evenTests (hh : Match S b a z a' z')
    (h : Realization S b a z P) (h' : Realization S b a' z' Q) : EvenTests P Q := by
  intro n hn he l f hf
  let F := fun i => componentTest (N := 2) (l i) (f i)
  exact sub_eq_zero.mp (tendsto_nhds_unique
    (((h.field.2 n F).2.2).sub (h'.field.2 n F).2.2) (hh n hn he l f hf))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
