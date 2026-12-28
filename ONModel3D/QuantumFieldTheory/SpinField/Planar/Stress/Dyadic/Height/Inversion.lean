module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Order

/-! # Central inversion of the single height layer

The finite cell convention only affects a null boundary of the uniform
phase. The full lattice formula is used for the pointwise transformation,
so that no boundary exceptions are needed in the marked reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height

open MeasureTheory QFTInfra.Foundation StatisticalMechanics
open Root (embed nearest phase offsetLaw)

theorem window_neg (x : Point 2) : window (-x) = window x := by
  simp only [window,Pi.neg_apply,neg_sq]

theorem value_neg (b : Table) (x : Point 2) : value (fun j => b (-j)) (-x) = value b x := by
  rw [value_eq_sum, value_eq_sum]
  congr 2
  refine Eq.trans ?_ ((Equiv.neg Site).tsum_eq
    (fun j => (b j).val * window (x - embed j)))
  refine tsum_congr fun j => ?_
  simp only [Equiv.neg_apply, map_neg, sub_neg_eq_add]
  rw [show -x - embed j = -(x + embed j) by abel, window_neg]

def invert (ω : Label) : Label := (-ω.1, fun i => ω.2 (-i))

theorem level_invert (k : ℕ) (D : ℝ) (ω : Label) (i : Site) :
    level k D (invert ω) i = level k D ω (-i) := by
  have he : point k D (-i) = -point k D i := by simp only [point,map_neg,smul_neg]
  simp only [level,invert,he]
  rw [show point k D i - -ω.1 = -(-point k D i - ω.1) by abel, value_neg]

theorem offset_neg : MeasurePreserving (fun x : Point 2 => -x) offsetLaw.toMeasure
    offsetLaw.toMeasure := by
  have h := (Measure.measurePreserving_neg (volume : Measure (Point 2))).restrict_preimage
    Root.measurableSet_cell
  have he : ((fun x : Point 2 => -x) ⁻¹' Root.cell) =
      Set.pi Set.univ (fun _ : Fin 3 => Set.Ioc (-(1 : ℝ) / 2) (1 / 2)) := by
    ext x
    simp only [Set.mem_preimage, Root.mem_cell, Pi.neg_apply, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_Ioc]
    apply forall_congr'
    intro i
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  have hx : ((fun x : Point 2 => -x) ⁻¹' Root.cell) =ᵐ[volume] Root.cell := by
    rw [he, volume_pi]
    exact Measure.ae_eq_set_pi fun _ _ => Ico_ae_eq_Ioc.symm
  rw [Measure.restrict_congr_set hx] at h
  exact h

theorem table_neg :
    MeasurePreserving (fun b : Table => fun j => b (-j)) uniform uniform :=
  ⟨Measurable.of_eval fun j => measurable_pi_apply (-j),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => (volume : Measure unitInterval))
      (f := fun j => -j) (Equiv.neg Site).injective⟩

theorem preserving_invert : MeasurePreserving invert law.toMeasure law.toMeasure := by
  have : SFinite uniform := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  exact offset_neg.prod table_neg

def orderedFlip (p : Ordered) : Ordered :=
  ((-p.1.1, invert p.1.2), fun i => p.2 (-i))

theorem orderedFlip_level (k : ℕ) (D : ℝ) (p : Ordered) (i : Site) :
    level k D (orderedFlip p).1.2 (-i) = level k D p.1.2 i := by
  simp only [orderedFlip, level_invert, neg_neg]

theorem orderedFlip_priority (p : Ordered) (i : Site) :
    (orderedFlip p).2 (-i) = p.2 i := by
  simp only [orderedFlip, neg_neg]

theorem preserving_orderedFlip :
    MeasurePreserving orderedFlip orderedLaw.toMeasure orderedLaw.toMeasure := by
  have : SFinite uniform := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  have : SFinite law.toMeasure := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  exact (offset_neg.prod preserving_invert).prod table_neg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height
end
