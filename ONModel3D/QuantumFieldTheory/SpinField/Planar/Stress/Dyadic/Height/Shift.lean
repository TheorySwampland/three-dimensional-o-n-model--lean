module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Bounds
public import Mathlib.Probability.Independence.InfinitePi

/-! # Joint invariance of phase and private random coefficients

Each coefficient is an independent uniform draw. When the layer moves,
the integer part of the new offset reindexes these draws. This
reindexing depends on the old offset and preserves its conditional law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height

open MeasureTheory QFTInfra.Foundation StatisticalMechanics
open Root (embed nearest phase offsetLaw)

open ProbabilityTheory

theorem independent :
    iIndepFun (fun j : Site => fun b : Table => b j) uniform :=
  iIndepFun_infinitePi (P := fun _ => (volume : Measure unitInterval))
    (X := fun (_ : Site) y => y) fun _ => measurable_id

theorem eval_preserving (j : Site) :
    MeasurePreserving (fun b : Table => b j) uniform (volume : Measure unitInterval) :=
  measurePreserving_eval_infinitePi (fun _ => volume) j

theorem table_preserving (k : Site) :
    MeasurePreserving (fun b : Table => fun j => b (j - k)) uniform uniform :=
  ⟨Measurable.of_eval fun j => measurable_pi_apply (j-k),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => (volume : Measure unitInterval))
      (f := fun j => j-k) (Equiv.subRight k).injective⟩

theorem preserving_translate (x : Point 2) :
    MeasurePreserving (translate x) law.toMeasure law.toMeasure := by
  have hp : MeasurePreserving (fun y => phase (y-x)) offsetLaw.toMeasure offsetLaw.toMeasure :=
    by simpa only [sub_eq_add_neg] using Root.phase_preserving (-x)
  have : SFinite uniform := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  change MeasurePreserving (translate x) (offsetLaw.toMeasure.prod uniform)
    (offsetLaw.toMeasure.prod uniform)
  refine hp.skew_product (g := fun y (b : Table) j => b (j - nearest (y-x)))
    ?_ (.of_forall fun _ => (table_preserving _).map_eq)
  exact Measurable.of_eval fun j => measurable_select.comp
    ((measurable_const.sub (Root.measurable_nearest.comp
      (measurable_fst.sub measurable_const))).prodMk measurable_snd)

theorem preserving_shift (k : ℕ) (D : ℝ) (j : Site) :
    MeasurePreserving (shift k D j) law.toMeasure law.toMeasure :=
  preserving_translate _

theorem level_shift (k : ℕ) (D : ℝ) (j : Site) (ω : Label) (i : Site) :
    level k D (shift k D j ω) i = level k D ω (j + i) := by
  let m := nearest (ω.1 - point k D j)
  have he : point k D i - phase (ω.1 - point k D j) =
      point k D (j+i) - ω.1 + embed m := by
    unfold phase m point
    rw [map_add,smul_add]
    abel
  simp only [level,value,shift,translate,he,Root.nearest_add,Root.phase_add]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show nearest (point k D (j + i) - ω.1) + m + l - nearest (ω.1 - point k D j) =
    nearest (point k D (j+i) - ω.1) + l by unfold m; abel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height
end
