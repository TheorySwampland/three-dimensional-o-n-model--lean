module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.History.Records
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.History.Post
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite product of reports can be relabeled freely. Its support
consists of all bottom inputs, while its cost counts only visible cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

namespace Entry

open Critical Reference
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A I J ι : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype ι] [DecidableEq ι]
    {m n b c j : ℕ} {K : Channel (width m) A} {S : Finset Site} {D E : Set Site}
    {P : Kernel (↥S → A) I} {Q : Kernel (↥S → A) J}

structure Bundle (K : Channel (width m) A) (n b : ℕ) (D : Set Site)
    (P : Kernel (↥S → A) I) where
  ι : Type
  [finite : Fintype ι]
  item : ι → Ring
  depth : ∀ i, (item i).1 + 1 ≤ n
  card : ∑ i, (item i).2.card ≤ b
  within : ∀ i, support K (item i) ⊆ S
  localize : ∀ i, ↑(support K (item i)) ⊆ D
  separate : Pairwise fun i l => Disjoint (support K (item i)) (support K (item l))
  index : I ≃ (∀ i, Output A (item i))
  product : ∀ x y, P.prob x y = ∏ i, (sample K (item i) (within i)).prob x (index y i)

attribute [local instance] Bundle.finite

theorem relabel {F : (↥S → A) → I → ℝ} (h : Survey.Sensed K b n F) (e : J ≃ I) :
    Survey.Sensed K b n (fun x y => F x (e y)) := by
  let f := fun i j => if i = e j then (1:ℝ) else 0
  have hv (i) : ∑ j, f i j = 1 := by
    rw [← Equiv.sum_comp e.symm]
    simp [f]
  have hh := h.post (g := f) (by intro i j; unfold f; split <;> simp) hv
  simpa only [f,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using hh

theorem Bundle.sensed [Nonempty A] (h : Bundle K n b D P) : Survey.Sensed K b n P.prob := by
  have hh := Survey.Sensed.records K (fun i => (h.item i).1) (fun i => (h.item i).2)
    h.depth h.within h.card h.separate
  rw [show P.prob = fun x y => ∏ i, (sample K (h.item i) (h.within i)).prob x (h.index y i) from
    funext fun x => funext (h.product x)]
  exact relabel hh h.index

theorem Bundle.reads (h : Bundle K n b D P) {x y : ↥S → A}
    (e : ∀ i : ↥S, i.val ∈ D → x i = y i) : P.prob x = P.prob y := by
  funext z
  rw [h.product,h.product]
  refine prod_congr rfl fun i _ => ?_
  have hi : project (h.within i) x = project (h.within i) y :=
    funext fun j => e _ (h.localize i j.property)
  exact congrArg (fun a => (rows K (h.item i).2 (h.item i).1 a).mass (h.index z i)) hi

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
