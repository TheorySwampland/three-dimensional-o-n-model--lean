module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Visit

/-! The finite Gibbs posterior converges in the original Hilbert
space. Every coefficient of the limiting operator preserves regular
tests. The finite-order error is summable in each moment with
every polynomial spatial weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)
open Restart.Layer (potential potential_zero)

variable {ι : Type*} {h : Row ι hk}

variable [DecidableEq ι]

def finiteWeights (e : Estimates hk) (h : Row ι hk) (h₀ : h 0 = 0) (n : ℕ) :
    Density ι e :=
  boltzmann e (fun d => potential hk n (h d)) (by rw [h₀,potential_zero])

def Stage.plain (ι : Type*) (hk : K.push q = q) (j : ℕ → ℕ)
    (hj : ∀ n, n ≤ j n ∧ j n ≤ n+1) : Stage ι hk where
  level := j
  range := hj
  extra := 0
  zero _ := rfl
  bound _ := Moderate.zero hk
  outside _ := .of_forall fun _ => ⟨0,Supported.zero hk _⟩

omit [DecidableEq ι] in
theorem boltzmann_eq (e : Estimates hk) {u v : Row ι hk} {hu : u 0 = 0} {hv : v 0 = 0}
    (h : u = v) : boltzmann e u hu = boltzmann e v hv := by
  subst u
  rfl

omit [DecidableEq ι] in
theorem Stage.plain_eq (e : Estimates hk) (h₀ : h 0 = 0)
    (j : ℕ → ℕ) (hj : ∀ n, n ≤ j n ∧ j n ≤ n+1) :
    let s := Stage.plain ι hk j hj
    exponential e (s.full h) (s.full_zero h₀) = fun n => finiteWeights e h h₀ (j n) := by
  intro s
  funext n
  unfold exponential finiteWeights
  apply boltzmann_eq
  exact funext fun d => zero_add (potential hk (j n) (h d))

theorem Screen.increment (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (d : ι →₀ ℕ) (f : regular hk) :
    Small (fun n => read (finiteWeights e h h₀ (n+1)) (cubes.box (n+1)) f d -
      read (finiteWeights e h h₀ n) (cubes.box n) f d) := by
  have hl (n : ℕ) : n ≤ n+1 ∧ n+1 ≤ n+1 := ⟨Nat.le_succ _,le_rfl⟩
  have hr (n : ℕ) : n ≤ id n ∧ id n ≤ n+1 := ⟨le_rfl,Nat.le_succ _⟩
  have h₁ := Stage.compare (Stage.plain ι hk (fun n => n+1) hl) (Stage.plain ι hk id hr)
    he hh h₀ f d
  rw [Stage.plain_eq e h₀ _ hl,Stage.plain_eq e h₀ _ hr] at h₁
  exact h₁

theorem Screen.approaches (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0) :
    ∃ T : (ι →₀ ℕ) → Module.End ℝ (regular hk), Approaches (finiteWeights e h h₀) cubes.box T ∧
      ∀ d f, Close (fun n => read (finiteWeights e h h₀ n) (cubes.box n) f d)
        (fun _ => T d f) :=
  realize _ (he.increment hh h₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
