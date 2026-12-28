module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Channel

/-! Compute the two adjacent detector readings from finite cylinders on
the same layer. No independence of the fine letters is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open MeasureTheory UniqueCFT.Report
open scoped Classical

variable {A E : Type*} [Fintype A] {b : ℕ}

/-- A finite list of detector columns, combined into one vector test. -/
structure Detector (A E : Type*) where
  sites : Finset Site
  test : (↥sites → A) → E

namespace Channel

variable (K : Channel b A)

/-- All fine sites needed by the coarse finite test. -/
def support (s : Finset Site) : Finset Site :=
  s.biUnion fun i => K.cell.image fun j => b • i + j

def address {s : Finset Site} (i : ↥s) (j : ↥K.cell) : ↥(K.support s) :=
  ⟨b • i.val + j.val, Finset.mem_biUnion.mpr ⟨i, i.property,
    Finset.mem_image.mpr ⟨j, j.property, rfl⟩⟩⟩

def block (s : Finset Site) (y : ↥(K.support s) → A) : Law (↥s → A) :=
  Law.array fun i => K.rule (y ∘ K.address i)

variable [MeasurableSpace A] [MeasurableSingletonClass A]

/-- A finite matrix on patterns effects one step on every marginal. -/
theorem update (q : Letters A) (s : Finset Site) (a : ↥s → A) :
    entries (K.push q) s a =
      ∑ y, entries q (K.support s) y * (K.block s y).mass a := by
  let R := (K.support s).restrict (π := fun _ => A)
  have hm : Measurable R := Finset.measurable_restrict _
  let f := fun y => (K.block s y).mass a
  rw [entries_push]
  change (∫ x, f (R x) ∂q.toMeasure) = _
  rw [← integral_map hm.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_measureReal_apply hm (measurableSet_singleton y)]
  rfl

end Channel

namespace Detector

variable [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Detector A E)

/-- Evaluation is also defined on a signed candidate table. -/
def eval (p : Table A) : E := ∑ a, p X.sites a • X.test a

theorem continuous_eval : Continuous X.eval := by
  unfold eval
  refine continuous_finsetSum _ fun a _ => ?_
  fun_prop

/-- Pull the detector back through the private randomizations. -/
def pull (K : Channel b A) : Detector A E where
  sites := K.support X.sites
  test y := ∑ a, (K.block X.sites y).mass a • X.test a

variable [MeasurableSpace A]

def read (q : Letters A) : E := X.eval (entries q)

theorem continuous_read [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] :
    Continuous X.read := X.continuous_eval.comp continuous_entries

variable [MeasurableSingletonClass A]

theorem read_eq_integral [CompleteSpace E] (q : Letters A) :
    X.read q = ∫ x, X.test (X.sites.restrict x) ∂q.toMeasure := by
  have hm := Finset.measurable_restrict (X := fun _ : Site => A) X.sites
  rw [← integral_map hm.aemeasurable (Integrable.of_finite (f := X.test)).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_measureReal_apply hm (measurableSet_singleton y)]
  rfl

theorem read_pull (K : Channel b A) (q : Letters A) :
    (X.pull K).read q = X.read (K.push q) := by
  simp only [read, eval, pull, K.update, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]
  rfl

theorem eval_pull {K : Channel b A} {p : Table A} {q : Letters A} (h : Stationary K p q) :
    (X.pull K).eval p = X.eval p := by
  rw [← h.table]
  exact (X.read_pull K q).trans (congrArg X.read h.fixed)

end Detector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
