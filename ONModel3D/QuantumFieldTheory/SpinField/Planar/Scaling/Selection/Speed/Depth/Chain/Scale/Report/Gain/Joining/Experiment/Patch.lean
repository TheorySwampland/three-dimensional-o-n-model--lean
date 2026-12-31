module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Pullback
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Ports

/-! A patch in the restarted trial acts on the original sample by selecting
the corresponding retained coordinates, including the new word inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Growth.Private (Volume)
open Joining.Shield.Frontier (Ordered)
open scoped Classical Topology

variable {B U : Type} {m i N : ℕ}

variable {L R : Layout m} {k : ℕ} {b : U → B}

open Joining.Shield.Raw.Exchange (patch)
open Joining.Shield.Layer (Cut Unchanged)

namespace Extends

variable (h : Extends L R k)

def source : L.Index → R.Index
  | .inl p => .inr ⟨(k,R.down k p.1.val p.2),
      R.closed k p.1.val (h.node 0 _ ((L.base _).mpr p.1.property)) p.2⟩
  | .inr z => .inr (h.embed z)

def select (M : Finset R.Index) : Finset L.Index := univ.filter fun i => h.source i ∈ M

theorem mem_select (M : Finset R.Index) (i : L.Index) :
    i ∈ h.select M ↔ h.source i ∈ M := by simp [select]

variable [Nonempty U]

theorem patch_project (M : Finset R.Index) (x y : R.State B U) :
    h.project b (patch M x y) = patch (h.select M) (h.project b x) (h.project b y) := by
  funext i
  cases i with
  | inl p =>
    have hp (w : R.State B U) : h.project b w (.inl p) = b (w (h.source (.inl p))) :=
      congrArg b (R.atom_eq w (R.closed k p.1.val
        (h.node 0 _ ((L.base _).mpr p.1.property)) p.2))
    rw [hp]
    by_cases hm : h.source (.inl p) ∈ M <;> simp only [patch,h.mem_select,hp,hm,ite_true,ite_false]
  | inr z =>
    change patch M x y (h.source (.inr z)) = _
    by_cases hm : h.source (.inr z) ∈ M <;>
      simp only [patch,h.mem_select,hm,ite_true,ite_false] <;> rfl

theorem cut {M : Finset R.Index} {Q : Ports (L.State B U)} {I V : Finset Site}
    (hc : Cut Q I V (h.select M)) : Cut (pullback Q (h.project b)) I V M := by
  refine ⟨?_,?_,?_⟩
  · intro x y j hj
    exact (congrArg (fun u => Q.all j u (h.project b y)) (h.patch_project (b := b) M x y)).mpr
      (hc.inner _ _ j hj)
  · intro x y j hj
    exact (congrArg (fun u => Q.all j u (h.project b x)) (h.patch_project (b := b) M x y)).mpr
      (hc.outer _ _ j hj)
  intro x y he j hj
  exact (congrArg (fun u => Q.kept j u (h.project b y)) (h.patch_project (b := b) M x y)).mpr
    (hc.kept _ _ he j hj)

end Extends

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
