module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Prediction

/-! The two cubic readings on the reciprocal mesh. The orbit of each of
the original polarizations recovers its full projection. The magnetic factors
and the cell volumes coincide with those in the smeared lattice observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open ContactGrid
open scoped Topology

/-- The first center carries the tensor. There are two magnetic spectators. -/
abbrev Sites := Fin 3 → Site

abbrev Colors := Fin 2 → Fin 2

abbrev Index := Fin 3 × Fin 3

/-- Each column is evaluated at the same center as the rest of its orbit. -/
def wordAt (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (l : Colors) (X : Observable) (x : Sites) : ℝ :=
  ∫ σ, X (QFTInfra.Lattice.MaximalCorrelation.translate (x 0) σ) * spinWord z b l (Fin.tail x) σ ∂ν.toMeasure

def test (u : Test) (p : Part) (l : Colors) (t : Index) : Config 2 3 → ℝ :=
  testWeight u.magnetic (u.window p) (fun _ => 1) l t

/-- The lattice pairing of a single projected observable in all its
orientations with the velocity and the two compact magnetic probes. -/
def measured (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (n : ℕ) (u : Test) (p : Part) (X : Observable) : ℝ :=
  ∑ l : Colors, ∑ t : Index,
    gridSum (mesh n) (test u p l t)
      (wordAt ν z (mesh n) l (orbitSum (Insertion.pair t) p X))

/-- The two readings of the true stress include its original cell scale. -/
def latticeReading (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Y : Part → ℕ → Observable) (n : ℕ) (u : Test) : ℝ :=
  measured ν z n u .diagonal (Y .diagonal n) + measured ν z n u .shear (Y .shear n)

/-- Neither the argument nor the unit of this template varies with n. -/
def base (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (p : Part) : Observable :=
  template Δ B z (D.base p) (polarization p)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {Δ B : ℝ} {D : Calibration} {p : Part}

theorem wordAt_smul (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (l : Colors) (X : Observable) (r : ℝ) (x : Sites) :
    wordAt ν z b l (r • X) x = r * wordAt ν z b l X x := by
  simp only [wordAt, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem measured_smul (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (n : ℕ) (u : Test) (p : Part) (X : Observable) (r : ℝ) :
    measured ν z n u p (r • X) = r * measured ν z n u p X := by
  simp only [measured, orbitSum_smul, gridSum, wordAt_smul]
  simp_rw [Finset.mul_sum, ← tsum_mul_left]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => tsum_congr fun x => ?_
  ring

private def partOf (t : Index) : Part := if t.1 = t.2 then .diagonal else .shear

private theorem test_wrong (u : Test) (l : Colors) (t : Index)
    (h : p ≠ partOf t) (y : Config 2 3) :
    test u p l t y = 0 := by
  have he (A : Tensor) : component A p t.1 t.2 = 0 := by
    by_cases hh : t.1 = t.2
    · cases p <;> simp_all [partOf, component]
    · cases p <;> simp_all [partOf, component]
  simp only [test, testWeight, Test.window, he, zero_div, zero_mul, mul_zero]

private theorem component_pair (t : Index) :
    component (Insertion.pair t) (partOf t) = Insertion.pair t := by
  rcases t with ⟨i, j⟩
  by_cases h : i = j
  · subst j
    ext a b
    by_cases hab : a = b
    · subst b
      simp [partOf, component]
    · by_cases hai : a = i
      · subst a
        simp [partOf, component, hab, Insertion.pair]
      · simp [partOf, component, hab, Ne.symm hai, Insertion.pair]
  · have he : (Insertion.pair (i,j)).diag = 0 := by
      funext a
      by_cases ha : a = i
      · subst a
        simp [Insertion.pair, Ne.symm h]
      · simp [Insertion.pair, Ne.symm ha]
    simp [partOf, h, component, he]

private theorem matched_part (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (a : Spacing) (n : ℕ) (t : Index) :
    readTensor Δ B z D a n (Insertion.pair t) (fun _ => .reference) =
    multiplier D a (partOf t) •
      orbitSum (Insertion.pair t) (partOf t) (base Δ B z D (partOf t)) := by
  conv_lhs => rw [← component_pair t]
  rw [readTensor_component, readPart]
  simp only [template_component_orbit Δ B z _ _ (Insertion.pair_symm t), base]

/-- In the original calibration the tensor multiplier is constant on the
center sum. All three rotated copies carry this same multiplier. -/
theorem reference_measured (hS : IsRawField S) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (n : ℕ) (u : Test) (p : Part) :
    reference ν S Δ B z D n u p =
      multiplier D (mesh n) p * measured ν z n u p (base Δ B z D p) := by
  rw [reference, smeared_eq_lattice ν Δ B z D hS _ _ _ u.compact_magnetic (u.isWindow p)]
  simp only [lattice, measured, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => ?_
  rw [gridSum, gridSum, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  by_cases hp : p = partOf t
  · subst p
    have he := word_cons ν Δ B z D (mesh n) n (fun _ => .reference) l t (x 0) (Fin.tail x)
    rw [Fin.cons_self_tail] at he
    rw [he]
    simp only [mixedWord, wordAt, test, matched_part, Pi.smul_apply, smul_eq_mul,
      mul_assoc, integral_const_mul]
    ring
  · change _ ^ _ * (test u p l t _ * _) = _
    simp only [test_wrong u l t hp, zero_mul, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
