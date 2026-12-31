module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Sewn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Spot

/-! Keep the initial masks during both the final exchange and
a local replacement. Private child inputs on a crossing edge have
already been accounted for by the board. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Draw Evidence Probe Weight)
open Frontier.Letter.Physical (daughter extract common feed stopped)
open Experiment (Layout)
open Recovery.Letter (Word)
open scoped Classical

variable {B U : Type} {m : ℕ} {L : Layout m} {b : U → B}
    {x y : Draw L.region (L.State B U)} {i j : L.Index}
    {z : ↥L.nodes}


open Sensor (board parent pins children label cell pixel)
open History (Stage grade Disclosure)

variable {σ : Sensor L} {s : List (Stage (Word B m × U))}
    {T : Type} {t : T}
open Issue (one source)
open StatisticalMechanics

open Frontier.Letter.Physical (Closed)

variable {O : Finset Site} {h : ℕ} {Q : Ports (L.State B U)} {n : ℕ}
open Raw.Exchange (patch splice Access)
variable {I S : Finset Site} {R : Finset L.Index} {a : Mask s.length}
    {u v w : L.State B U}

theorem selectedPrefix.trans (h : selectedPrefix b s a z u v) (g : selectedPrefix b s a z v w) :
    selectedPrefix b s a z u w :=
  ⟨h.1.trans g.1,fun j hj => (h.2 j hj).trans (g.2 j hj)⟩

theorem selectedPrefix.symm (h : selectedPrefix b s a z u v) : selectedPrefix b s a z v u :=
  ⟨h.1.symm,fun _ hi => (h.2 _ hi).symm⟩

theorem selectedPrefix.of_cell (h : (board σ b).Cell (.inr z) x y) :
    selectedPrefix b s a z x.2 y.2 :=
  ⟨label.mp h.label_eq,fun j _ => congrArg (History.grade s j) (Sensor.cell.mp h)⟩

namespace Target

variable (d : Target L b s h O Q)

def top (j : Site) (hj : j ∈ O) : ↥L.nodes := ⟨(h,j),d.root j hj⟩

def covers (R : Finset L.Index) :=
  ∀ i ∈ R, ∃ j, ∃ hj : j ∈ O, Below L (.inr (d.top j hj)) i

theorem off (hr : d.covers R) (u v : L.State B U) :
    ∀ j ∉ O, Q.all j (patch R u v) u := by
  refine d.outer _ _ fun i hi => ite_eq_right fun he => ?_
  obtain ⟨j,hj,hg⟩ := hr _ he
  exact hi j hj hg

theorem sewn (hr : d.covers R) (hi : I ⊆ O)
    (h₀ : ∀ j, ∀ hj : j ∈ I, ∀ i, Below L (.inr (d.top j (hi hj))) i → i ∈ R) :
    Sewn (board σ b) Q I O S R where
  inner _ _ _ j hj := d.inner _ _ j (hi hj) (fun i he => ite_eq_left (h₀ _ hj i he))
  outer x y _ := d.off hr x.2 y.2
  kept x y hc j hj he := by
    have hg := (mem_sdiff.mp hj).1
    apply d.kept _ _ _ hg
    by_cases ht : Sum.inr (d.top j hg) ∈ R
    · exact (selectedPrefix.of_cell (hc.new ht)).symm
    exact (selectedPrefix.of_cell (hc.old ht)).symm.trans (d.visible _ _ j hg he)

variable {Y Y' C : Type} {f : L.State B U → Y} {g : Y → Y'} {c : L.State B U → C}
    {q : Spot L s.length}

theorem access (ht : Q.Test I O f c g) (hr : d.covers q.tree)
    (hf : q.Fits σ) (hi : I ⊆ O)
    (h₀ : ∀ j, ∀ hj : j ∈ I, ∀ i, Below L (.inr (d.top j (hi hj))) i → i ∉ q.tree)
    (h₁ : ∀ j, ∀ hj : j ∈ O, Sum.inr (d.top j hj) ∈ q.tree →
      ∀ x y, (q.known σ b s).code x y → selectedPrefix b s d.mask (d.top j hj) x y) :
    Access (Λ := L.region) (.record f) (q.known σ b s) q.raw q.tree := by
  refine ⟨fun _ _ he => (notMem_empty _ he).elim,?_⟩
  intro x y he
  refine ht.long _ _ ?_ (d.off hr _ _)
  apply ht.short
  · exact fun j hj => d.inner _ _ j (hi hj) (fun i h => ite_eq_right (h₀ _ hj i h))
  intro j hj
  have hg := (mem_sdiff.mp hj).1
  have hc := (q.subtree σ b hf).cross he
  apply d.kept _ _ j hg
  by_cases hm : Sum.inr (d.top j hg) ∈ q.tree
  · exact (selectedPrefix.of_cell (hc.new hm)).symm.trans (h₁ j hg hm _ _ he.2).symm
  exact (selectedPrefix.of_cell (hc.old hm)).symm

end Target

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
