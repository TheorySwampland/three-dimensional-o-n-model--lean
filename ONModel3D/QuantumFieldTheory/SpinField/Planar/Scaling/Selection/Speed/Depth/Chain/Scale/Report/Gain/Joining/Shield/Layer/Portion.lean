module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Grades
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Actual

/-! The grade mask on one finite set matches the deterministic
prefix of the task. The center is not selected. The local active
word determines the previously disclosed part at every mother. -/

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
open Carrier MeasureTheory NonGaussian
open UniqueCFT.Report (Law)
open Experiment (Rows PricesAt Independent)
open Frontier.Letter.Physical (indexDecidable below below_closed below_pairwise mem_below
  independent originalAt daughterLaw feed_mean)
open Carrier.Balance (Image attach)
open LayerBridge.Exterior (read)
open Lottery (Table family full Factors)

variable [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U}
    {G : Balance.Book (Word B m) U}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {N k ℓ : ℕ} {P : Recovery.Letter.Sensor (Word B m) 0 ℓ}
    {a : Stage (Word B m × U)} {δ : ℝ}


open Stress.Fixed.Construction.Mesh.Root.Block (index tile)
open History (atIndex)
variable {s₀ : List (Stage (Word B m × U))} {j₀ : Fin s₀.length}
    {q : Spot L s₀.length} {θ : ↥(box N) → ↥L.nodes}
    {i₀ : ↥(box N)} {t₀ : ℕ}

namespace Spot

structure Portion (q : Spot L s₀.length) (j₀ : Fin s₀.length)
    (θ : ↥(box N) → ↥L.nodes) (i₀ : ↥(box N)) (t₀ : ℕ) : Prop where
  graded : Graded q j₀
  home : q.home = .inr (θ i₀,some j₀)
  fresh : q.home ∉ q.past
  wide : ∀ i : ↥(box N), i.val ∈ StatisticalMechanics.move i₀.val (box t₀) →
    Sum.inr (θ i) ∈ q.mothers
  image : ∀ j : ↥L.nodes, Sum.inr j ∈ q.mothers → ∃ i, θ i = j

def chosen (q : Spot L s₀.length) (j₀ : Fin s₀.length) (θ : ↥(box N) → ↥L.nodes) : Set Site :=
  {z | ∃ i : ↥(box N), i.val = z ∧ Sum.inr (θ i,some j₀) ∈ q.past}

omit [Nonempty B] [Nonempty U] [Fintype B] [Fintype U]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem mem_chosen (i : ↥(box N)) : i.val ∈ chosen q j₀ θ ↔ Sum.inr (θ i,some j₀) ∈ q.past := by
  refine ⟨?_,fun h => ⟨i,rfl,h⟩⟩
  rintro ⟨j,hj,h⟩
  cases Subtype.ext hj
  exact h

variable {w : Weight L.region (L.State B U)}
    (g : Link P J (atIndex s₀ j₀) δ)

omit [Nonempty B] [Nonempty U] in
theorem Portion.factors (h : Portion q j₀ θ i₀ t₀)
    (hc : Disclosure (b ∘ Prod.snd) s₀) (σ : Sensor L)
    {R T : Finset Site} (he : ∀ j ∈ R, index 0 ℓ j ∉ T) :
    Factors (g.project θ b) (q.probe σ b s₀ w) ((q.known σ b s₀).join (angles _ R))
      ℓ (chosen q j₀ θ) T i₀ t₀ := by
  constructor
  · rw [mem_chosen,← h.home]
    exact h.fresh
  · exact Evidence.left _ _
  · intro j hj
    rcases mem_union.mp hj with hj|hj
    · rw [h.graded.empty] at hj
      exact (notMem_empty _ hj).elim
    exact he j hj
  · intro x y hz
    refine ⟨(h.graded.known hc).mpr (fun j hj => ?_),rfl⟩
    obtain ⟨i,rfl⟩ := h.image _ hj
    exact ⟨(g.prior _ _).mpr (hz i).1,fun h₀ => (g.grade _ _).mpr
      ((hz i).2 (decide_eq_true (mem_chosen i |>.mpr h₀)))⟩
  · intro x y hu i hi
    have hx := (h.graded.known (σ := σ) hc).mp hu _ (h.wide _ hi)
    exact ⟨(g.prior _ _).mp hx.1,fun hm => (g.grade _ _).mp (hx.2 ((mem_chosen i).mp hm))⟩
  intro x y hu hxy
  apply Evidence.view_eq.mpr
  refine Evidence.same_join.mpr ⟨hu,?_⟩
  rw [h.home]
  exact ⟨fun _ hj => (notMem_empty _ hj).elim,(History.grade_eq.mpr ((g.grade _ _).mpr hxy)).symm⟩

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
