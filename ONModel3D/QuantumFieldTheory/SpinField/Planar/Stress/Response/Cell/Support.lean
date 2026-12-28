module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Orbit

/-! The enlarged supports for the smeared two- and three-point measurements
are fixed compact sets of distinct centers. The cap on the averaging scale is
uniform over all color labels and tensor entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Cell

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Metric ContactGrid

namespace Buffer

variable {u : Test} (d : Buffer u)

def left : Set (Point 2) := cthickening d.radius (tsupport ⇑u.left)

def right : Set (Point 2) := cthickening d.radius (tsupport ⇑u.right)

def pair : Set (Config 2 2) := {y | y 0 ∈ d.left ∧ y 1 ∈ d.right}

def triple (p : Part) : Set (Config 2 3) :=
  {y | y 0 ∈ tsupport (u.window p) ∧ y 1 ∈ d.left ∧ y 2 ∈ d.right}

theorem compact_left : IsCompact d.left := u.compact_left.isCompact.cthickening

theorem compact_right : IsCompact d.right := u.compact_right.isCompact.cthickening

theorem pair_compact : IsCompact d.pair := by
  have he : d.pair = {y : Config 2 2 | ∀ i : Fin 2, y i ∈ ![d.left, d.right] i} := by
    ext y
    simp [pair, Fin.forall_fin_two]
  rw [he]
  apply isCompact_pi_infinite
  intro i
  fin_cases i
  · exact d.compact_left
  · exact d.compact_right

theorem triple_compact (p : Part) : IsCompact (d.triple p) := by
  have he : d.triple p = {y : Config 2 3 | ∀ i : Fin 3,
      y i ∈ ![tsupport (u.window p), d.left, d.right] i} := by
    ext y
    simp [triple, Fin.forall_fin_succ]
  rw [he]
  apply isCompact_pi_infinite
  intro i
  fin_cases i
  · exact (u.isWindow p).1
  · exact d.compact_left
  · exact d.compact_right

theorem pair_injective (y : Config 2 2) (h : y ∈ d.pair) : Function.Injective y := by
  have he : y 0 ≠ y 1 := fun e => Set.disjoint_left.mp d.apart
    (show y 1 ∈ d.left from e ▸ h.1) h.2
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (he hij).elim
  · exact (he hij.symm).elim
  · rfl

theorem triple_injective (p : Part) (y : Config 2 3) (h : y ∈ d.triple p) :
    Function.Injective y := by
  have ht := u.support_window p h.1
  have h₁ : y 0 ≠ y 1 := fun e =>
    strain_off (d.inner (y 0) (e.symm ▸ h.2.1)) ht
  have h₂ : y 0 ≠ y 2 := fun e =>
    strain_off (a := 0) (d.outer (y 0) (e.symm ▸ h.2.2)) ht
  rw [← Fin.cons_self_tail y, Fin.cons_injective_iff]
  refine ⟨?_, d.pair_injective _ h.2⟩
  rintro ⟨i, hi⟩
  fin_cases i
  · exact h₁ hi.symm
  · exact h₂ hi.symm

theorem test_support (r : ℝ) (p : Part) (l : Colors) (t : Index) :
    tsupport (test (d.sample r) p l t) ⊆ d.triple p := by
  intro y hy
  obtain ⟨q, ⟨hz, h⟩, rfl⟩ := testWeight_support
    (d.sample r).compact_magnetic ((d.sample r).isWindow p) (fun _ => 1) l t hy
  exact ⟨hz, d.probe_support u.left u.compact_left r (tsupport_first (d.sample r).left (h 0)),
    d.probe_support u.right u.compact_right r (tsupport_first (d.sample r).right (h 1))⟩

theorem continuous_sample_left : Continuous (fun p : ℝ × Point 2 => (d.sample p.1).left p.2) :=
  (average_smooth u.left).continuous.comp
    ((d.continuous_scale.comp continuous_fst).prodMk continuous_snd)

theorem continuous_sample_right : Continuous (fun p : ℝ × Point 2 => (d.sample p.1).right p.2) :=
  (average_smooth u.right).continuous.comp
    ((d.continuous_scale.comp continuous_fst).prodMk continuous_snd)

theorem continuous_magnetic (i : Fin 2) :
    Continuous (fun p : ℝ × Point 2 => (d.sample p.1).magnetic i p.2) := by
  fin_cases i
  · exact d.continuous_sample_left.smul continuous_const
  · exact d.continuous_sample_right.smul continuous_const

theorem continuous_magnetic_entry (i j : Fin 2) :
    Continuous (fun q : ℝ × Config 2 3 => (d.sample q.1).magnetic i (q.2 i.succ) j) := by
  have h : Continuous (fun q : ℝ × Config 2 3 => (q.1, q.2 i.succ)) :=
    continuous_fst.prodMk ((continuous_apply i.succ).comp continuous_snd)
  have g := (d.continuous_magnetic i).comp h
  have hu : Continuous (fun v : SpinSpace 2 => v j) := (EuclideanSpace.proj j).continuous
  have h' := hu.comp g
  exact h'

theorem continuous_test (p : Part) (l : Colors) (t : Index) :
    Continuous (fun q : ℝ × Config 2 3 => test (d.sample q.1) p l t q.2) := by
  simp only [test, testWeight, sample_window, one_mul]
  refine ((((u.isWindow p).continuous_entry t.1 t.2).comp
    ((continuous_apply 0).comp continuous_snd)).div_const 2).mul ?_
  exact continuous_finsetProd _ fun i _ => d.continuous_magnetic_entry i (l i)

/-- The weight of the rigid translation acting on the first magnetic probe. -/
def derivativePair (r : ℝ) (y : Config 2 2) : ℝ :=
  axisDerivative 0 (d.sample r).left (y 0) * (d.sample r).right (y 1)

theorem continuous_derivativePair :
    Continuous (fun q : ℝ × Config 2 2 => d.derivativePair q.1 q.2) := by
  have he (r : ℝ) (x : Point 2) :
      axisDerivative 0 (d.sample r).left x = average (axisDerivative 0 u.left) (d.scale r) x :=
    probe_derivative 0 u.left u.compact_left (d.scale r) x
  simp only [derivativePair, he]
  exact (((average_smooth (axisDerivative 0 u.left)).continuous.comp
    ((d.continuous_scale.comp continuous_fst).prodMk
      ((continuous_apply 0).comp continuous_snd)))).mul
    (d.continuous_sample_right.comp (continuous_fst.prodMk
      ((continuous_apply 1).comp continuous_snd)))

theorem derivativePair_support (r : ℝ) :
    tsupport (d.derivativePair r) ⊆ d.pair := by
  refine closure_minimal ?_ d.pair_compact.isClosed
  intro y hy
  change axisDerivative 0 (d.sample r).left (y 0) * (d.sample r).right (y 1) ≠ 0 at hy
  have hl := StatisticalMechanics.Stiffness.Joint.tsupport_axisDerivative_subset 0
    (d.sample r).left (subset_tsupport _ (left_ne_zero_of_mul hy))
  exact ⟨d.probe_support u.left u.compact_left r hl,
    d.probe_support u.right u.compact_right r (subset_tsupport _ (right_ne_zero_of_mul hy))⟩

end Buffer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Cell
end
