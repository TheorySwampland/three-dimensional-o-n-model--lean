module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Table

/-! The mean square of a root change is a single finite-table
quantity. On a homogeneous letter law it is exactly the energy
per tested interior site, without an error at the outer boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk

open Reference Fisher MeasureTheory Finset
open scoped Classical

variable {A : Type} {U T V : Finset Site} {J : Finset (↥V)}
    (a d : A) (f : (↥U → A) → ℝ)

def finiteRoot (x : ↥(offsets U) → A) :=
  root a d f fun i => if hi : i ∈ offsets U then x ⟨i,hi⟩ else a

theorem root_restrict (x : Site → A) :
    finiteRoot a d f ((offsets U).restrict x) = root a d f x :=
  root_reads a d f _ _ fun _ hi => dite_eq_left hi

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}

theorem measurable_root : Measurable (root a d f) := by
  rw [← funext (root_restrict a d f)]
  exact (measurable_of_finite (finiteRoot a d f)).comp (Finset.measurable_restrict _)

theorem cylinder (q : Letters A) (g : (↥V → A) → ℝ) :
    ∫ x, g (V.restrict x) ∂q.toMeasure = ∑ x, entries q V x * g x := by
  have hm : Measurable (V.restrict (π := fun _ : Site => A)) := Finset.measurable_restrict V
  rw [← integral_map hm.aemeasurable (measurable_of_finite g).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun x _ => ?_
  rw [map_measureReal_apply hm (measurableSet_singleton x)]
  rfl

def density (q : Letters A) :=
  ∑ x, entries q (offsets U) x * (finiteRoot a d f x)^2

theorem density_eq (q : Letters A) :
    density a d f q = ∫ x, (root a d f x)^2 ∂q.toMeasure := by
  have he := cylinder q (fun x => (finiteRoot a d f x)^2)
  simp_rw [root_restrict] at he
  exact he.symm

variable (h : Covers U T V)

theorem single (hq : Homogeneous q) (hi : Inside U T J) (i : ↥V) (him : i ∈ J) :
    cost (entries q V) (toggle a d i) (table f h) = density a d f q := by
  have hm := measurable_shift (A := A) i.val
  have hs : q.toMeasure.map (shift i.val) = q.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (hq i.val)
  have he := cylinder q (fun x => (change (toggle a d i) (table f h) x)^2)
  simp_rw [table_change a d f h hi i him] at he
  refine he.symm.trans ?_
  rw [density_eq,← integral_map hm.aemeasurable
    ((measurable_root a d f).pow_const 2).aestronglyMeasurable,hs]

theorem extensive (hq : Homogeneous q) (hi : Inside U T J) :
    energy (entries q V) J (toggle a d) (table f h) = J.card * density a d f q := by
  rw [energy,sum_congr rfl (fun i him => single a d f h hq hi i him),sum_const,nsmul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk
