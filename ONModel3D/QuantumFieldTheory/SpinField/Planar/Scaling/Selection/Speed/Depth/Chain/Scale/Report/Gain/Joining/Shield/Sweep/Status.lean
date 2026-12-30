module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Compare

/-! Each candidate is visited at most once. A single
report can agree or disagree. Revealing the whole box always marks
the site, and may additionally expose a large local error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep

open Finset Function
open scoped Classical

inductive Status
  | fresh
  | agree
  | first
  | second
  | hit
  deriving DecidableEq

abbrev State (T : Type) := T → Status

def start (T : Type) : State T := fun _ => .fresh

/-- The charge decreases on average under either kind of disclosure. -/
structure Control {T : Type} (θ : ℝ) (W : State T → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ W s
  first : ∀ s i, s i = .fresh → W (update s i .agree) ≤ W (update s i .first)
  single : ∀ s i, s i = .fresh → W (update s i .agree) +
    (W (update s i .first) - W (update s i .agree)) * (2*θ) ≤ W s
  second : ∀ s i, s i = .fresh → W (update s i .hit) ≤ W (update s i .second)
  bulk : ∀ s i, s i = .fresh → W (update s i .second) -
    (W (update s i .second) - W (update s i .hit)) * (θ/4) ≤ W s

variable {T : Type} {s : State T} {i : T} {θ : ℝ} {W : State T → ℝ}

theorem Control.sum {ι : Type} {W : ι → State T → ℝ} {I : Finset ι}
    (h : ∀ j ∈ I, Control θ (W j)) :
    Control θ (fun s => ∑ j ∈ I, W j s) := by
  constructor
  · exact fun s => sum_nonneg fun j hj => (h j hj).nonneg s
  · exact fun s i hi => sum_le_sum fun j hj => (h j hj).first s i hi
  · intro s i hi
    simpa only [sum_add_distrib,sum_sub_distrib,← sum_mul] using
      sum_le_sum (s := I) (fun j hj => (h j hj).single s i hi)
  · exact fun s i hi => sum_le_sum fun j hj => (h j hj).second s i hi
  intro s i hi
  simpa only [sum_sub_distrib,← sum_mul] using
    sum_le_sum (s := I) (fun j hj => (h j hj).bulk s i hi)

variable [Fintype T]

def left (s : State T) : ℕ := (univ.filter fun i => s i = .fresh).card

theorem advance (hi : s i = .fresh) {m : Status} (hm : m ≠ .fresh) :
    left (update s i m) < left s := by
  have he : (univ.filter fun j => update s i m j = .fresh) =
      (univ.filter fun j => s j = .fresh).erase i := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [hm]
    simp [hj]
  unfold left
  rw [he]
  exact card_erase_lt_of_mem (by simp [hi])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep
end
