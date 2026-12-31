module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Frozen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Support

/-! The early exterior condition suffices for arbitrary tests. All
interior records and all retained grades use only lower generations. -/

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


open Frontier.Letter.Physical (mem_below Descends)
open Delete (Knows shrink)

theorem Below.descends (h : Below L i j) : Descends L i j :=
  (mem_filter.mp (mem_below.mpr h)).2

def rangeTo (L : Layout m) (n : ℕ) := univ.filter fun i => L.level i ≤ n

theorem mem_rangeTo : i ∈ rangeTo L n ↔ L.level i ≤ n := by simp [rangeTo]

theorem range_closed (L : Layout m) (n : ℕ) : Closed (rangeTo L n) :=
  fun z hz d => mem_rangeTo.mpr ((Below.daughter z d).descends.bound.trans (mem_rangeTo.mp hz))

theorem label_at (he : u i = v i) : extract b u i = extract b v i := by
  rw [← Sensor.signal_eq,← Sensor.signal_eq,he]

theorem parent_at (he : ∀ j, Below L (.inr z) j → u j = v j) :
    parent b z u = parent b z v :=
  Prod.ext (funext fun d => label_at (he _ (Below.daughter z d))) (he _ (.self _ _))

namespace Target

variable (d : Target L b s h O Q)
    {Y Y' C : Type} {f : L.State B U → Y} {g : Y → Y'} {c : L.State B U → C}

theorem knows (ho : d.Outer) (hi : I ⊆ O) (ht : Q.Test I O f c g) :
    Knows (rangeTo L (h+1)) (.record f) ∧ Knows (rangeTo L (h+1)) (.record c) := by
  have hh (u v : L.State B U) (he : ∀ i ∈ rangeTo L (h+1), u i = v i)
      (j : Site) (hj : j ∈ O) (i : L.Index) (hb : Below L (.inr (d.top j hj)) i) :=
    he i (mem_rangeTo.mpr hb.descends.bound)
  have ha (u v : L.State B U) (he : ∀ i ∈ rangeTo L (h+1), u i = v i) (j) (hj : j ∈ I) :=
    d.inner u v j (hi hj) (hh u v he j (hi hj))
  refine ⟨fun u v he => Eq.symm (ht.long u v (ht.short u v (ha u v he) ?_)
      (ho u v fun i hi _ => he i (mem_rangeTo.mpr hi))),
    fun u v he => (ht.center u v (ha u v he)).symm⟩
  intro j hj
  have hg := (mem_sdiff.mp hj).1
  exact d.kept u v j hg ⟨label_at (hh u v he j hg _ (.self _ _)),
    fun a _ => congrArg (grade s a) (parent_at (hh u v he j hg))⟩

theorem lower_sewn (hr : d.covers R) (hi : I ⊆ O)
    (h₀ : ∀ j, ∀ hj : j ∈ I, ∀ i, Below L (.inr (d.top j (hi hj))) i → i ∈ R) :
    Sewn (shrink (board σ b) (rangeTo L (h+1))) Q I O S R where
  inner _ _ _ j hj := d.inner _ _ j (hi hj) (fun i he => ite_eq_left (h₀ _ hj i he))
  outer x y _ := d.off hr x.2 y.2
  kept x y hc j hj he := by
    have hg := (mem_sdiff.mp hj).1
    apply d.kept _ _ _ hg
    have ht : Sum.inr (d.top j hg) ∈ rangeTo L (h+1) := mem_rangeTo.mpr le_rfl
    by_cases hx : Sum.inr (d.top j hg) ∈ R
    · have hh := hc.new hx
      exact (selectedPrefix.of_cell (σ := σ) (b := b)
        ⟨Delete.inputs ht hh.toInputs,hh.atom⟩).symm
    have hh := hc.old hx
    exact (selectedPrefix.of_cell (σ := σ) (b := b)
      ⟨Delete.inputs ht hh.toInputs,hh.atom⟩).symm.trans (d.visible _ _ j hg he)

end Target

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
