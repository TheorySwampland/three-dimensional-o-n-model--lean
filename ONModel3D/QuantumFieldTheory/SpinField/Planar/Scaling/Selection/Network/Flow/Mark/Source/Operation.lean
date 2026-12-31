module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Substitute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Scheme

/-! Read a finite choice of free and finished words under arbitrary substitution, including the branch merge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source

open Finset
open Speed.Depth.Radial.Magnetic.Word.Cut (Program Wall)
open Speed.Depth.Radial.Magnetic.Word
open scoped Classical

variable {α β ι κ J : Type} [CommRing J] [Algebra ℝ J]
    (L : Space J →ₗ[J] J) (a : α → Space J) (g : β → J)

omit [Algebra ℝ J] in
private theorem closed (w : Multiset (Cut.Slot α β)) :
    (w.map (algebraMap J (Cut.Free.Space J α) ∘ slot L a g)).prod =
      algebraMap J _ (w.map (slot L a g)).prod := by
  induction w using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero,Multiset.prod_zero,map_one]
  | cons i w h => rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,
      Multiset.prod_cons,h,map_mul,Function.comp_apply]

theorem expansion (P : Program α β) : value L a g P =
    ∑ i, (algebraMap ℝ J (P.weight i) * ((P.done i).map (slot L a g)).prod) •
      ((P.free i).map a).prod := by
  rw [value,Cut.Free.value,Program.value,map_sum]
  refine sum_congr rfl fun i _ => ?_
  have hh := closed L a g (P.done i)
  unfold slot at hh ⊢
  rw [hh,RingHom.comp_apply,mul_right_comm,← map_mul,← Algebra.smul_def,
    map_smul,substitute_product]

theorem word (w : Multiset α) : value L a g (Program.word w) = (w.map a).prod := by
  rw [value,Cut.Free.value,Program.value_word,substitute_product]

theorem combine [Fintype ι] (u : ι → ℝ) (P : ι → Program α β) :
    value L a g (Program.combine u P) = ∑ i, algebraMap ℝ J (u i) • value L a g (P i) := by
  rw [value,Cut.Free.value,Program.value_combine,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [RingHom.comp_apply,← Algebra.smul_def,map_smul]
  rfl

theorem merge {s : Diagram.Shape} (d : Finset (Diagram.Branch s)) (P : Diagram.Branch s → Program α β) :
    value L a g (Cut.Scheme.merge d P) = ∏ i ∈ d, value L a g (P i) := by
  rw [value,Cut.Free.value,Cut.Scheme.value_merge,map_prod]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source
end
