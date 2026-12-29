module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint

/-! Express a cylinder integral of the predictor as one integral
on the input law. The same formula applies to any finite set
of sites, including cubes with a translated center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open StatisticalMechanics MeasureTheory Reference Reading Reading.Orbit Filter Finset
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Function

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} (hk : K.push q = q)

theorem column (S : Finset Site) (v : ↥S → A) (f : Hilbert q) :
    (∫ y in event S v, step hk f y ∂q.toMeasure) =
      ∫ x, f x * (K.block S ((K.support S).restrict x)).mass v ∂q.toMeasure := by
  let V := K.support S
  let W (w : ↥V → A) := event V w
  have hm (w) : MeasurableSet (W w) := measurable_event V w
  have hd : Pairwise (Disjoint on W) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj => hij
      ((show V.restrict x = i from hi).symm.trans hj)
  have he : (⋃ w, W w) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨V.restrict x,rfl⟩
  have hi (w) : Set.EqOn (fun x => f x * (K.block S w).mass v)
      (fun x => f x * (K.block S (V.restrict x)).mass v) (W w) := by
    intro x hx
    exact congrArg (fun z => f x * (K.block S z).mass v)
      (show V.restrict x = w from hx).symm
  have hf := (Lp.memLp f).integrable (by norm_num)
  have ha := integral_iUnion_fintype (μ := q.toMeasure) hm hd fun w =>
    (hf.mul_const _).integrableOn.congr_fun (hi w) (hm w)
  rw [he,setIntegral_univ] at ha
  rw [Terminal.column hk S v f (show K.support S ⊆ V from le_rfl),ha]
  refine sum_congr rfl fun w _ => ?_
  exact ((setIntegral_congr_fun (hm w) (hi w).symm).trans (integral_mul_const _ _)).symm

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem columns_shift (K : Channel (width m) A) (u : Site) (S : Finset Site) (v : ↥S → A) (x : Site → A) :
    (K.block (move u S) ((K.support (move u S)).restrict x)).mass
      (v ∘ (moveIndex u S).symm) =
      (K.block S ((K.support S).restrict (Reference.shift (width m • u) x))).mass v := by
  change (∏ i : ↥(move u S), (K.rule (K.input x i.val)).mass (v ((moveIndex u S).symm i))) =
    ∏ i : ↥S, (K.rule (K.input (Reference.shift (width m • u) x) i.val)).mass (v i)
  refine (Fintype.prod_equiv (moveIndex u S) _ _ (fun i => ?_)).symm
  rw [Equiv.symm_apply_apply]
  change (K.rule (K.input (Reference.shift (width m • u) x) i.val)).mass (v i) =
    (K.rule (K.input x (u+i.val))).mass (v i)
  have he : K.input (Reference.shift (width m • u) x) i.val = K.input x (u + i.val) := by
    funext j
    simp only [Channel.input,Reference.shift,smul_add,add_assoc]
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
