module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.First
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Mass
import Mathlib.Tactic.Linarith

/-! The actual height screen of `growth/height.md` and the relaxed event
of `height/transfer.md`. The former only uses the child's label. In
particular it is a valid test even on a bridge to a different endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height

open Budget MeasureTheory
open Wave (Space)
open scoped ENNReal

variable {I Ω : Type*}

/-- The strict prefix of the first arrival at the enlarged child.
`l` is the old gradient length at the *parent* center. -/
def screen (loc : I → Site) (K A : ℝ) (s : Segment) (F : Space → ℝ) (l : ℝ)
    (b : Site) (w : List I) : Prop :=
  First (fun z => enlarged K s.u b (loc z))
    (fun z => enlarged 8 s.v b (loc z) →
      F (point (loc z)) ≤ F (center s.u b) + A * (2 : ℝ) ^ s.u * l) w

/-- The centered relaxation at the last sublevel. This test may now use
the position of the old endpoint itself, as in `height/transfer.md`. -/
def wide (loc : I → Site) (K A₁ : ℝ) (s : Segment) (F : Space → ℝ) (l : ℝ)
    (b : Site) (w : List I) : Prop :=
  First (fun z => Inside (point b) ((K + 4) * (2 : ℝ) ^ s.u) (point (loc z)))
    (fun z => enlarged 8 s.v b (loc z) →
      F (point (loc z)) ≤ F (point b) + A₁ * (2 : ℝ) ^ s.u * l) w

/-- Reuse this same event family for short steps, long steps and crossing.
`F s` is the height at the end of s, `G s` the old gradient length. -/
def test (loc : I → Site) (K A : ℝ) (F G : Segment → Ω → Space → ℝ) : Event I Ω :=
  fun s b w => {ω | screen loc K A s (F s ω) (G s ω (center s.v (loc b))) (loc b) w}

def wideTest (loc : I → Site) (K A₁ : ℝ) (F G : Segment → Ω → Space → ℝ)
    (s : Segment) (b : I) (w : List I) : Set Ω :=
  {ω | wide loc K A₁ s (F s ω) (G s ω (center s.v (loc b))) (loc b) w}

variable {loc : I → Site} {K A A₁ l : ℝ} {s : Segment} {b b' : Site}
  {f : Space → ℝ} {p w v : List I} {j : I} {F G : Segment → Ω → Space → ℝ}

/-- This is the exact decision at a specified first hit. The arrival
point and the arbitrary suffix have no role in the height inequalities. -/
theorem screen_iff_at (hp : ∀ z ∈ p, ¬enlarged K s.u b (loc z))
    (hj : enlarged K s.u b (loc j)) :
    screen loc K A s f l b (p ++ j :: v) ↔
      ∀ z ∈ p, enlarged 8 s.v b (loc z) →
        f (point (loc z)) ≤ f (center s.u b) + A * (2 : ℝ) ^ s.u * l :=
  first_iff_at (hit := fun z => enlarged K s.u b (loc z)) hp hj

theorem screen_hit (h : screen loc K A s f l b w) :
    ∃ j ∈ w, enlarged K s.u b (loc j) :=
  First.hit_mem h

/-- The test at the new segment may start afresh at the parent's
arrival, without knowing the earlier word. -/
theorem screen_drop_parent (hK : 8 ≤ K) (hs : s.u ≤ s.v)
    (hp : ∀ z ∈ p, ¬enlarged K s.v b (loc z)) :
    screen loc K A s f l b (p ++ w) ↔ screen loc K A s f l b w := by
  refine first_drop_ancestor (A := fun z => enlarged K s.v b (loc z)) hp
    (fun _ h => enlarged_nested (by linarith only [hK]) hs h) ?_
  exact fun _ hz h => (hz (enlarged_mono h hK)).elim

theorem screen_congr (hs : s.u ≤ s.v) (h : tile s.u b = tile s.u b') :
    screen loc K A s f l b w ↔ screen loc K A s f l b' w := by
  simp only [screen, enlarged, center_congr h, center_congr (tile_mono hs h)]

theorem test_congr (hs : s.u ≤ s.v) {x y : I} (h : tile s.u (loc x) = tile s.u (loc y)) :
    test loc K A F G s x w = test loc K A F G s y w := by
  unfold test
  rw [center_congr (tile_mono hs h)]
  exact Set.ext fun _ => screen_congr hs h

/-- At a later stopping box the old test is already determined. -/
theorem test_suffix {x : I} {n : ℕ} (hK : 2 ≤ K) (hn : n ≤ s.u)
    (hp : ∃ z ∈ p, enlarged K n (loc x) (loc z)) :
    test loc K A F G s x (p ++ w) = test loc K A F G s x p := by
  obtain ⟨z, hz, h⟩ := hp
  exact Set.ext fun _ => first_suffix_iff ⟨z, hz, enlarged_nested hK hn h⟩

/-- Use the same weight for every endpoint in the current cell, and
read it on the history through the current arrival alone. This also
covers the empty prefix of the segment list. -/
theorem weight_at_arrival {a : ℝ} {L : List Segment} {x y : I} {n : ℕ} {ω : Ω}
    (hK : 2 ≤ K) (ho : ∀ t ∈ L, n ≤ t.u ∧ t.u ≤ t.v)
    (hxy : tile n (loc x) = tile n (loc y))
    (hp : ∃ z ∈ p, enlarged K n (loc x) (loc z)) :
    weight a L (test loc K A F G) x (p ++ w) ω = weight a L (test loc K A F G) y p ω := by
  refine weight_congr fun t ht => ?_
  obtain ⟨hn, huv⟩ := ho t ht
  rw [test_suffix hK hn hp, test_congr huv (tile_mono hn hxy)]

theorem measurableSet_test [MeasurableSpace Ω] (hF : ∀ x, Measurable fun ω => F s ω x)
    (hG : ∀ x, Measurable fun ω => G s ω x) (x : I) (w : List I) :
    MeasurableSet (test loc K A F G s x w) := by
  unfold test screen
  apply measurableSet_first
  intro z
  by_cases hz : enlarged 8 s.v (loc x) (loc z)
  · simp only [hz, true_implies]
    exact measurableSet_le (hF _) ((hF _).add (measurable_const.mul (hG _)))
  · simp [hz]

theorem screen_wide (h : screen loc K A s f l b w)
    (hc : f (center s.u b) + A * (2 : ℝ) ^ s.u * l ≤
      f (point b) + A₁ * (2 : ℝ) ^ s.u * l) :
    wide loc K A₁ s f l b w :=
  First.weaken h (fun _ hz => enlarged_wide hz) (fun _ hz hq => (hz hq).trans hc)

/-- Height comparison on the entire spatial word. Only the two local
errors on the scale of the child and the shift to its center are paid. -/
theorem screen_of_max {x : I} {fstar : Space → ℝ} {e d : ℝ}
    (hK : 1 / 2 ≤ K) (hx : x ∈ w)
    (hmax : ∀ z ∈ w, fstar (point (loc z)) ≤ fstar (point (loc x)))
    (htail : ∀ z, enlarged 8 s.v (loc x) z → |fstar (point z) - f (point z)| ≤ e)
    (hc : f (point (loc x)) ≤ f (center s.u (loc x)) + d)
    (hA : 2 * e + d ≤ A * (2 : ℝ) ^ s.u * l) :
    screen loc K A s f l (loc x) w := by
  refine first_of_forall hx (enlarged_self hK s.u (loc x)) ?_
  intro z hz hq
  have hb := enlarged_self (by norm_num : (1 : ℝ) / 2 ≤ 8) s.v (loc x)
  have hb' := (abs_le.mp (htail _ hb)).2
  have hz' := (abs_le.mp (htail _ hq)).1
  linarith only [hz', hb', hmax z hz, hc, hA]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
end
