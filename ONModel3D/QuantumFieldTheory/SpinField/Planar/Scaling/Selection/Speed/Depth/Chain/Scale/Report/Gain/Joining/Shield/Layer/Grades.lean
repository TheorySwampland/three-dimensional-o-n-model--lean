module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Spot

/-! Identify the actual local prefix with an adjacent-grade mask.
The complete private history of later channels is part of the
coarser record on both sides of the mask. -/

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
open History (atIndex before_iff grade_eq)
variable {q : Spot L s.length} {a : Fin s.length} {j : ↥L.nodes} {u v : L.State B U}

namespace Spot

structure Graded (q : Spot L s.length) (a : Fin s.length) : Prop where
  parents : ∀ z ∈ q.mothers, ∃ j, z = .inr j
  prior : ∀ j, Sum.inr j ∈ q.mothers → ∀ l < a, Sum.inr (j,some l) ∈ q.past
  bound : ∀ j l, Sum.inr (j,some l) ∈ q.past → l ≤ a

def Masked (q : Spot L s.length) (a : Fin s.length) (b : U → B)
    (j : ↥L.nodes) (u v : L.State B U) :=
  (atIndex s a).before (parent b j u) (parent b j v) ∧
  (Sum.inr (j,some a) ∈ q.past → (atIndex s a).read (parent b j u) (parent b j v))

variable (h : Graded q a) (hc : Disclosure (b ∘ Prod.snd) s)

include h in
theorem Graded.empty (σ : Sensor L) (b : U → B) : (q.known σ b s).pins = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp hi
  obtain ⟨z,hz⟩ := h.parents _ (q.previous j hj)
  change i ∈ pins σ (source j) at he
  rw [hz] at he
  exact notMem_empty _ he

include h hc in
theorem Graded.known : (q.known σ b s).code u v ↔
    ∀ j, Sum.inr j ∈ q.mothers → Masked q a b j u v := by
  have prior (j : ↥L.nodes) := before_iff hc.order (parent b j u) (parent b j v) a
  constructor
  · intro he j hj
    refine ⟨(prior j).mpr ⟨congrFun he.1 ⟨_,hj⟩,fun l hl => ?_⟩,
      fun hm => grade_eq.mp (Eq.symm (he.2 _ hm))⟩
    exact Eq.symm (he.2 _ (h.prior j hj l hl))
  intro he
  have coarse (j : ↥L.nodes) (hj : Sum.inr j ∈ q.mothers) :
      extract b u (.inr j) = extract b v (.inr j) := ((prior j).mp (he _ hj).1).1
  refine ⟨funext fun j => ?_,?_⟩
  · obtain ⟨k,hk⟩ := h.parents j j.property
    change extract b u j.val = extract b v j.val
    rw [hk]
    exact coarse k (hk ▸ j.property)
  rintro (p|⟨j,_|l⟩) hj
  · rfl
  · exact (coarse _ (q.previous _ hj)).symm
  have hg := he j (q.previous _ hj)
  rcases (h.bound _ _ hj).lt_or_eq with hl|rfl
  · exact (((prior j).mp hg.1).2 l hl).symm
  exact (grade_eq.mpr (hg.2 hj)).symm

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
