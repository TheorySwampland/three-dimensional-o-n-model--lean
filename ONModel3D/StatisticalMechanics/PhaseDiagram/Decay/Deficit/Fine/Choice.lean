module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Signed
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Induct

/-! A simultaneous merging with a choice of offsets. All options use the same
blocks, capacities and averages. Only the positions of untouched labels and their
unaveraged readings differ, slow/fine.md, before (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open MeasureTheory Finset Cumulant Function

variable {ι Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An unshifted merging and the frames obtained by shifting any subset of its
untouched labels. A label has two possible readings before its chosen layer. -/
structure Choice (ι Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) where
  base : Tower ι Ω μ
  frame : Finset ι → Frame ι
  first : ι → Ω → ℝ
  other : ι → Ω → ℝ

namespace Choice

variable (W : Choice ι Ω μ) [DecidableEq ι]

/-- The averaging and the fixed insertion stay unchanged. -/
def view (U : Finset ι) : Tower ι Ω μ := { W.base with frame := W.frame U }

/-- Replace just the readings in the selected slots. -/
def pick (U : Finset ι) (D : Dress ι Ω Unit) : Dress ι Ω Unit :=
  { D with read := fun u k => if k ∈ U then W.other k else D.read u k }

/-- The signed value of a family with `H` the remaining differences. -/
def total (H : Finset ι) (s : State ι) (D : Dress ι Ω Unit) : ℝ :=
  alt H fun U => value μ W.base.model.move W.base.extra (fun _ => 1) s.blocks (W.pick U D)

variable [Fintype ι]

/-- Each choice is valid at its actual positions. The labels still to be joined
are single original readings, with the unit Lipschitz bound. -/
structure Ready (H : Finset ι) (A : ℝ) (l e e' : ℕ) (s : State ι) (D : Dress ι Ω Unit) : Prop where
  valid : ∀ U ⊆ H, (W.view U).Valid ∅ (fun _ => W.first) A l e e' s (W.pick U D)
  single : ∀ i ∈ H, D.read () i = W.first i ∧ D.lip i = 1 ∧ D.count i = 1

variable {W} {H U : Finset ι} {A : ℝ} {l e e' : ℕ} {s : State ι} {D : Dress ι Ω Unit}

theorem Ready.family (V : W.Ready H A l e e' s D) : Family s.blocks :=
  (V.valid ∅ (empty_subset _)).family

theorem Ready.card (V : W.Ready H A l e e' s D) : ∑ C ∈ s.blocks, #C ≤ W.base.label :=
  (V.valid ∅ (empty_subset _)).card_sum

theorem Ready.weaken (V : W.Ready H A l e e' s D) {f f' : ℕ} (he : f ≤ e) (he' : f' ≤ e') :
    W.Ready H A l f f' s D :=
  ⟨fun U hU => (V.valid U hU).weaken he he', V.single⟩

theorem Ready.next (V : W.Ready H A l 0 0 s D) (hg : ∀ U, (W.view U).Good) :
    W.Ready H A (l+1) 2 2 s D :=
  ⟨fun U hU => (V.valid U hU).next (hg U), V.single⟩

omit [Fintype ι]
variable (W)

theorem pick_empty (D : Dress ι Ω Unit) : W.pick ∅ D = D := by simp [pick]

theorem total_empty (s : State ι) (D : Dress ι Ω Unit) :
    W.total ∅ s D = value μ W.base.model.move W.base.extra (fun _ => 1) s.blocks D := by
  rw [total, alt_empty, pick_empty]

theorem pick_set (D : Dress ι Ω Unit) {i : ι} (hi : i ∉ U) (F : Unit → Ω → ℝ) (a : ℝ) (m : ℕ) :
    W.pick U (D.set i F a m) = (W.pick U D).set i F a m := by
  unfold pick Dress.set
  congr 1
  funext u k
  by_cases hk : k = i
  · subst k; simp [hi]
  · simp [hk]

theorem pick_renew (l : ℕ) (i : ι) :
    W.pick U (W.base.renewDress l D i) = (W.view U).renewDress l (W.pick U D) i := rfl

theorem pick_cut {i : ι} (hi : i ∉ U) :
    (W.view U).cutRead l s (W.pick U D) i = W.base.cutRead l s D i := by
  funext u
  simp only [Tower.cutRead, Tower.trim, view, pick, ite_eq_right hi]

end Choice
end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
