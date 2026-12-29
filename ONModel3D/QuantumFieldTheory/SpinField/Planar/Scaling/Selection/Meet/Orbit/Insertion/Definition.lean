module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment

/-! Polynomial growth and rapid decay of finite observation tables.
All bounds use the actual fixed letter law and all finite moments.
The two classes are stable under the finite operations in the
coefficient recursion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

def moment (p : ℕ) (f : regular hk) : ℝ :=
  lpNorm f.val p q.toMeasure

def Moderate (f : ℕ → regular hk) : Prop :=
  ∀ p : ℕ, 2 ≤ p → ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ n in atTop, moment p (f n) ≤ C * weight d n

def Small (f : ℕ → regular hk) : Prop :=
  ∀ p : ℕ, 2 ≤ p → ∀ d : ℕ, Summable fun n => weight d n * moment p (f n)

def Close (f g : ℕ → regular hk) : Prop := Small (f-g)

def Supported (V : Finset Site) (f : regular hk) : Prop :=
  (source hk).localize V f.val = f.val

def productSeq (f g : ℕ → regular hk) (n : ℕ) := times (f n) (g n)

def observe (e : Estimates hk) (S : ℕ → Finset Site) (f : ℕ → regular hk) (n : ℕ) :=
  finite_step e (S n) (f n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
