module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Frame

/-! # Independent random ordering of a second reporting grid

The ordering is sampled separately from the private heights. Reindexing
both collections by the translated grid preserves the joint law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height

open MeasureTheory QFTInfra.Foundation StatisticalMechanics
open Root (embed nearest phase offsetLaw)

open Root (Frame)

theorem ae_ne {i j : Site} (hij : i ≠ j) :
    ∀ᵐ b ∂uniform, b i ≠ b j := by
  let f (b : Table) := (b i, b j)
  have hm : Measurable f := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hf : uniform.map f =
      (volume : Measure unitInterval).prod (volume : Measure unitInterval) :=
    Measure.infinitePi_map_eval_prod (P := fun _ => (volume : Measure unitInterval)) hij
  refine ae_of_ae_map (p := fun p : unitInterval × unitInterval => p.1 ≠ p.2)
    hm.aemeasurable ?_
  rw [hf]
  apply (Measure.ae_prod_iff_ae_ae
    (p := fun p : unitInterval × unitInterval => p.1 ≠ p.2)
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  exact Filter.Eventually.of_forall fun x => (volume.ae_ne x).mono fun _ h => h.symm

theorem ae_injective : ∀ᵐ b ∂uniform, Function.Injective b := by
  have h (i j : Site) : ∀ᵐ b ∂uniform, b i = b j → i = j := by
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ _ => hij
    exact (ae_ne hij).mono fun _ h he => (h he).elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with b hb
  exact fun {i j} => hb i j

abbrev Ordered := (Point 2 × Label) × Table

def orderedLaw : ProbabilityMeasure Ordered :=
  ⟨(offsetLaw.toMeasure.prod law.toMeasure).prod uniform, inferInstance⟩

variable (k : ℕ) (D : ℝ) (L : Frame) (u : Site)

def ordered (p : Ordered) : Ordered :=
  (rebase k D L u p.1, p.2 ∘ (Frame.labels L u p.1.1).symm)

theorem ordered_value (p : Ordered) (i : Site) :
    (ordered k D L u p).2 (Frame.labels L u p.1.1 i) = p.2 i := by
  simp only [ordered, Function.comp_apply, Equiv.symm_apply_apply]

theorem preserving_ordered :
    MeasurePreserving (ordered k D L u) orderedLaw.toMeasure orderedLaw.toMeasure := by
  let g (p : Point 2 × Label) (b : Table) (j : Site) := b (j - Frame.carry L u p.1)
  have he : ordered k D L u = fun p : Ordered => (rebase k D L u p.1, g p.1 p.2) := by
    funext p
    refine Prod.ext rfl ?_
    funext j
    change p.2 (-(Frame.carry L u p.1.1) + j) = p.2 (j - Frame.carry L u p.1.1)
    rw [sub_eq_add_neg, add_comm]
  have : SFinite uniform := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  have : SFinite law.toMeasure := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  have : SFinite (offsetLaw.toMeasure.prod law.toMeasure) := inferInstance
  rw [he]
  refine (preserving_rebase k D L u).skew_product (g := g) ?_
    (.of_forall fun p => (table_preserving _).map_eq)
  exact Measurable.of_eval fun j => measurable_select.comp
    ((measurable_const.sub ((Frame.measurable_carry L u).comp measurable_fst.fst)).prodMk
      measurable_snd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height
end
