module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Corridor.Group
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Fee.Record

/-! One auxiliary placement shared by the full list of signed parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Corridor

open Finset

open QFTInfra.LatticeMaximalCorrelation (Normal)
open Cumulant.Model (IsFace)
open Merge (Strip Region Offset shares)

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {n : Normal} {x : κ → Site} {r : ℕ} {f : κ → ι → Fin 3}

open Mirror.Insert (Rule)
open Sheet (Motion)
open Signed (Track)
open Touch (Choice)

variable {α : Type} [DecidableEq ι] [DecidableEq α]
  {R : Rule ι α} {M : Motion R} {hit : ι → Finset κ} {T : Track κ (Choice R)}
  {L U : ι → ℤ} {i : ι} {j k : κ}

variable {p : ℤ} {m W : ℝ} {J : ℕ}

def auxiliary (T : Track κ (Choice R)) (hit : ι → Finset κ) (n : Normal) (L : ι → ℤ)
    (p : ℤ) (W : ℝ) : Track κ (Choice R) :=
  { T with
    y := T.x T.origin + Merge.offset (3*W) (Price.bounded (T.x T.origin)).choose (key T hit n L p)
    L := groups T hit n L p }

theorem Route.offset (h : Route M hit T n L U r) (p : ℤ) (W : ℝ) (z : Choice R) :
    Offset (3*W) (T.x z) (auxiliary T hit n L p W).y (groups T hit n L p z) := by
  have ho := Merge.offset_spec (h.key_eq (p := p) T.origin) (Price.bounded (T.x T.origin)).choose_spec
    (3*W)
  constructor
  · intro k j hh
    have he := (h.common ((h.shares_iff z).1 hh).1.symm).2 z
    exact he.trans (ho.same k j ((h.key_eq T.origin _ _).2 ((h.key_eq z _ _).1 hh)))
  · intro k j hh
    exact ho.far k j (fun he => hh ((h.key_eq z _ _).2 ((h.key_eq T.origin _ _).1 he)))

theorem Route.aux_link (h : Route M hit T n L U r) (p : ℤ) (W : ℝ) :
    Touch.Link M hit (auxiliary T hit n L p W) :=
  ⟨h.link.disjoint,h.link.incidence,h.link.move⟩

theorem Route.aux_space (h : Route M hit T n L U r) (p : ℤ) (W : ℝ) :
    Touch.Space M hit (auxiliary T hit n L p W) n L U r :=
  ⟨h.space.order,h.space.size,h.space.pos,h.space.interval,h.space.contain,h.space.disjoint,
    h.space.apart⟩

/-- A co-moving pair has to be wider than the last scale. All other comparisons with
a retained endpoint are between distinct strips. -/
def OpenPair (T : Track κ (Choice R)) (hit : ι → Finset κ) (m : ℝ) (J : ℕ) : Prop :=
  1 ≤ J → ∀ i, ∀ k ∈ hit i, ∀ j ∈ hit i, k ≠ j →
    ¬ Cumulant.Near (m^J) (T.x T.origin k) (T.x T.origin j)

theorem Route.compatible (h : Route M hit T n L U ⌊W/m⌋₊) (hw : 1 ≤ W) (hj : Merge.Levels m W J)
    (hp : ∀ z k, p + ⌊W/m⌋₊ ≤ T.x z k 0 ∨ T.x z k 0 ≤ p - ⌊W/m⌋₊) (ho : OpenPair T hit m J) :
    Fee.Compatible (auxiliary T hit n L p W) m W J := by
  refine ⟨h.region hp,fun z => Price.offset_mono (h.offset p W z) hw,h.fixed,?_⟩
  intro k hk j hne hJ hn
  obtain ⟨i,hi⟩ := h.cover k hk
  have h' := h.offset p W T.origin
  by_cases hh : shares (groups T hit n L p T.origin) k j
  · have he := (h.shares_iff T.origin).1 hh
    have hj' : j ∈ hit i := by
      rw [← inside (T := T) (n := n) (L := L), he.1, inside]
      exact hi
    refine ho hJ i k hi j hj' hne fun c => ?_
    have eq := congrFun (h'.same k j hh) c
    simp only [Pi.sub_apply] at eq
    rw [eq]
    exact hn c
  · have hm := h'.far k j hh (.axis 0) (.inl ⟨0,rfl⟩)
    let y := (auxiliary T hit n L p W).y
    change 3 * W ≤ |((2*y k 0 - 2*y j 0 : ℤ) : ℝ)| at hm
    rw [← mul_sub, Int.cast_mul, Int.cast_ofNat, abs_mul, abs_two] at hm
    have hd : |((y k 0 - y j 0 : ℤ) : ℝ)| ≤ W := (hn 0).trans hj.low
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Corridor
end
