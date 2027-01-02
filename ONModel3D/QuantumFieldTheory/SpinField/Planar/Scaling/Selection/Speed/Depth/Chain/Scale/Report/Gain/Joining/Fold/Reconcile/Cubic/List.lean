module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Order
public import Mathlib.Data.List.Forall2

/-! Order both readings by the same occurrences before comparing rounded
positions. The resulting factor is the product of the original color signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Network
open Network.Diagram (Shape Data)
open Recovery.Letter.Restart.Symmetry (Group3)
open Magnetic.Word.Geometry (Ready scene)
open Contact (marks)
open scoped Classical

variable {κ : Type} {F : Flow.Frame κ} {t t' : F.Tone} {a : Group3}
    {j : ℕ} {ε : ℝ} {w : Contact.Words t}

def factor (a : Group3) {s : Shape} (x : Data s) (v : Multiset (Cut.Atom s)) : ℝ :=
  (v.map (fun u => a.2.sign (Geometry.color x u))).prod

theorem sign_marks (a : Group3) (b : Flow.Mark.Book κ) (h : Ready ε t j w) :
    sign a (marks b t j w) = factor a (scene t) w := by
  rw [sign_map,marks,Short.code,List.map_map,factor,← Multiset.prod_map_toList]
  apply congrArg List.prod
  refine List.map_congr_left fun u hu => ?_
  rw [Function.comp_apply,Short.mark_eq b.unit _ t u (h.safe.allowed u (Multiset.mem_toList.mp hu))]

theorem factor_add (a : Group3) {s : Shape} (x : Data s) (u v : Multiset (Cut.Atom s)) :
    factor a x (u+v) = factor a x u * factor a x v := by
  rw [factor,factor,factor,Multiset.map_add,Multiset.prod_add]

private theorem mapped {I J K : Type} {f : I → J} {g : I → K} {R : J → K → Prop}
    {l : List I} (h : ∀ i ∈ l, R (f i) (g i)) : List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons u l ih =>
    exact .cons (h u (List.mem_cons_self ..)) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

namespace Motion

variable (p : Motion a (scene t) (scene t'))

def ordered (b : Flow.Mark.Book κ) (j : ℕ) (w : Contact.Words t) : List Signal.Mark :=
  (w.map p.atom).toList.map (turnMark a ∘
    Short.mark b.unit (Signal.step F j) F.period F.ratio.val (scene t) ∘ p.atom.symm)

theorem perm (b : Flow.Mark.Book κ) (j : ℕ) (w : Contact.Words t) :
    ((marks b t j w).map (turnMark a)).Perm (p.ordered b j w) := by
  rw [marks,Short.code,List.map_map,ordered,← Multiset.coe_eq_coe,← Multiset.map_coe,
    ← Multiset.map_coe,Multiset.coe_toList,Multiset.coe_toList,Multiset.map_map]
  simp only [Function.comp_def,Equiv.symm_apply_apply]

theorem displacement (b : Flow.Mark.Book κ) (h : Ready ε t j w) :
    List.Forall₂ (fun u v : Signal.Mark => u.2 = v.2 ∧
      ‖u.1 - (translation (Signal.step F j) F a t t' + v.1)‖ ≤ 1)
        (marks b t' j (w.map p.atom)) (p.ordered b j w) := by
  rw [ordered,marks,Short.code]
  refine mapped fun z hz => ?_
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toList.mp hz)
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  exact p.rounded_mark b.unit (Signal.step F j) u (h.safe.allowed u hu)

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
