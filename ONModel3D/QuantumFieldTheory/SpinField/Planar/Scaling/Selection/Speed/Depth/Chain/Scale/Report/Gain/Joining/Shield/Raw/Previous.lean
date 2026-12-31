module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Before
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Opportunity

/-! Previously disclosed records do not restrict a fresh task beyond
its local prefix. An intersecting earlier single disclosure is
covered by that prefix, and every bulk disclosure is disjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset Function MeasureTheory
open Sweep (State Status start)
open March (Zone Next Spacing)
open Shield.Tree (Balls)
open Frontier (Layout)
open scoped Classical

variable {T E I : Type} {A : I → Type} [MetricSpace E] {B : Balls T E} {Z : Zone B} {L : Layout T}
    {P : Panel T (∀ i, A i)} {s : State T} {D F J : Evidence (∀ i, A i)}
    {i j : T} {Λ : Finset Site}

namespace Exchange

variable {S : Finset Site} {R : Finset I}

theorem Access.of_adds (h : Access (Λ := Λ) D J S R) (ha : F.Adds D) :
    Access (Λ := Λ) F J S R :=
  ⟨fun i hi he => h.pins i hi (ha.1 he),fun u v he => ha.2 _ _ (h.code u v he)⟩

structure Free (P : Panel T (∀ i, A i)) (J : Evidence (∀ i, A i))
    (Z : Zone B) (L : Layout T) (i : T) (S : Finset Site) (R : Finset I) : Prop where
  previous : ∀ j, earlier Z L i j → Access (Λ := Λ) (P.one j) J S R
  distant : ∀ j, Z.use j → L.apart i j → Access (Λ := Λ) (P.one j) J S R ∧
    Access (Λ := Λ) (P.all j) J S R

theorem Free.accepts (h : Free (Λ := Λ) P J Z L i S R) (hs : Spacing Z L)
    (ho : March.Ordered Z s) (hi : Next Z s i) (j : T) :
    Access (Λ := Λ) (P.item j (s j)) J S R := by
  by_cases hf : s j = .fresh
  · rw [hf]
    exact ⟨fun _ _ h => (notMem_empty _ h).elim,fun _ _ _ => rfl⟩
  have hu := ho.used j hf
  by_cases ha : L.apart i j
  · obtain ⟨h₁,h₂⟩ := h.distant _ hu ha
    cases he : s j
    · exact (hf he).elim
    · exact h₁
    · exact h₁
    · exact h₂
    exact h₂
  have hn : i ≠ j := fun e => hf (e ▸ hi.fresh)
  have hb : B.radius i ≤ B.radius j :=
    le_of_not_gt fun h => hf (hi.later ho hs hu hn ha h.le)
  rw [hi.earlier hs hu hn ha hb]
  exact h.previous j ⟨hu,hn,ha,hb⟩

variable [Fintype T]

theorem Free.access (h : Free (Λ := Λ) P J Z L i S R) (hs : Spacing Z L)
    (ho : March.Ordered Z s) (hi : Next Z s i)
    (hd : Access (Λ := Λ) D J S R) : Access (Λ := Λ) (P.stage D s) J S R := by
  constructor
  · intro k hk he
    rcases mem_union.mp he with he|he
    · exact hd.pins k hk he
    obtain ⟨j,_,he⟩ := mem_biUnion.mp he
    exact (h.accepts hs ho hi j).pins k hk he
  intro x y he
  exact ⟨hd.code x y he,fun j => (h.accepts hs ho hi j).code x y he⟩

variable [Fintype I] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)]
    {V : T → Probe Λ (∀ i, A i)} {w : Weight Λ (∀ i, A i)}
    {x y a : Draw Λ (∀ i, A i)} {θ : ℝ}

theorem Correct.at_next (hc : Correct (V i) (P.one i) w S R)
    (h : Free (Λ := Λ) P (V i).known Z L i S R) (hs : Spacing Z L)
    (ho : March.Ordered Z s) (hi : Next Z s i)
    (hd : Access (Λ := Λ) D (V i).known S R)
    (hb : F.Adds D) (he : (V i).known.Adds (P.stage F (priorState Z L i)))
    (hp : Pair P (hits V θ) D F a a s x y) :
    Nonempty (Ready P D F s x y i V w) := by
  have hf : F.Adds F := ⟨Subset.refl _,fun _ _ h => h⟩
  exact hc.ready (h.access hs ho hi hd) (h.access hs ho hi (hd.of_adds hb))
    (he.trans (priorState_adds hb hs hi)) (he.trans (priorState_adds hf hs hi))
    (he.same (priorState_common hb hs hi hp))

end Exchange

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
