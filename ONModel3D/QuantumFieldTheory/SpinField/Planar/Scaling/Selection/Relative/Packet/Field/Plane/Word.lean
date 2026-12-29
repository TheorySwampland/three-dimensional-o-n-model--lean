module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Word.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Equivariance

/-! Disjoint word pairing with one translated table. The displacement
bound compares the lattice sup norm to the two box radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Reference Meet.Reading Stress MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
open Meet.Restart
open Equator.Rigid (normalizedLaw)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}

theorem word (v : Model Q Δ m A) {n k : ℕ} (f : (↥(box n) → A) → ℝ)
    (g : (↥(box k) → A) → ℝ) (i : Site) (hi : (n:ℝ)+k < ‖i‖) :
    ⟪(Hilbert.tests v.q).expand (box n) f,
      Layer.translate v.homogeneous i ((Hilbert.tests v.q).expand (box k) g)⟫ =
      ∫ ω, mean v.W n f ω * mean v.W k g (Annulus.move (embed i) ω) ∂(normalizedLaw Q).toMeasure := by
  have hs : Disjoint (box n) (move i (box k)) := by
    refine Finset.disjoint_left.mpr fun j hj hu => ?_
    rw [mem_move_box] at hu
    have ht := norm_sub_le j (j-i)
    rw [sub_sub_cancel] at ht
    exact hi.not_ge (ht.trans (add_le_add (Critical.mem_box_norm.mp hj) hu))
  rw [Layer.translate_expand,separated_table v.actual.draw hs]
  refine integral_congr_ae (.of_forall fun ω => congrArg (mean v.W n f ω * ·) ?_)
  let e := moveIndex i (box k)
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl A)) _ _ fun x => ?_
  change g (x ∘ e) * _ = g (x ∘ e) * _
  apply congrArg (g (x ∘ e) * ·)
  symm
  refine Fintype.prod_equiv e _ _ fun j => ?_
  change (v.W.law (ω.comp ((Reference.translate i).comp (Reference.translate j.val)))).mass (x (e j)) =
    (v.W.law (ω.comp (Reference.translate (i+j.val)))).mass (x (e j))
  rw [Reference.translate_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
