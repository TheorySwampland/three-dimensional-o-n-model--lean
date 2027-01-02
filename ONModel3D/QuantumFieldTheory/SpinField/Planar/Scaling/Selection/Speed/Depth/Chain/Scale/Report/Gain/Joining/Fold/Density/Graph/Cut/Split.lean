module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Read

/-! Separate the root insertion from the insertions in the two
disjoint collections of pieces closed below it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut WordJet PowerSeries TrivSqZeroExt
open scoped Classical

variable {α β : Type} (u v : Slot α β → Direction)

def root (P : Program α β) :=
  read v (fst (state u v P))

def closed (P A : Program α β) :=
  read u (fst (state u v A) * snd (state u v P))

theorem closed_plain {P : Program α β} (hp : P.plain) (A : Program α β) :
    closed u v P A = 0 := by
  rw [closed,state_plain u v hp,mul_zero,map_zero]

theorem split (A P : Program α β) :
    variation (A.mul P) u v =
      root u v (A.mul P) + (closed u v A P + closed u v P A) := by
  rw [← state_variation,root,closed,closed,state_mul,DualNumber.snd_mul,map_add]
  rw [mul_comm (snd (state u v A)),add_comm (read u (fst (state u v A) * _))]

theorem closed_mul (P Q A : Program α β) :
    closed u v (P.mul Q) A = closed u v P (A.mul Q) + closed u v Q (A.mul P) := by
  simp only [closed,state_mul,fst_mul,DualNumber.snd_mul,mul_add,map_add]
  rw [add_comm,← map_add,← map_add]
  congr 1
  ac_rfl

theorem closed_word (w : Multiset α) (A : Program α β) :
    closed u v (Program.word w) A = 0 :=
  closed_plain u v (fun _ => rfl) A

theorem closed_start (P : Program α β) :
    variation P u v = root u v P + closed u v P (Program.word 0) := by
  rw [← state_variation,root,closed,state_word,Multiset.map_zero,Multiset.prod_zero,fst_inl,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
