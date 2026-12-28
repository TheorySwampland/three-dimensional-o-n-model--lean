module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Pair
import Mathlib.Tactic.Linarith

/-! Two-radius readings in the order of limits required by the
angle experiment. The index of the realization tends to infinity
before the aperture tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

/-- All pairs of labels in each bounded window share the same threshold. -/
def Reads (V : ℕ → ℝ → ℝ → ℝ) (t : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ A ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ i in atTop,
    ∀ x y : ℝ, |x| ≤ A → |y| ≤ A →
      |V k (t i + x) (t i + y) - (f x + f y) / 2| < ε

variable {V : ℕ → ℝ → ℝ → ℝ} {t : ℕ → ℝ} {f g : ℝ → ℝ}

namespace Reads

theorem comp (h : Reads V t f) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    Reads V (t ∘ σ) f :=
  fun A ε hε => (h A ε hε).mono fun _ hk => hσ.eventually hk

theorem shift (h : Reads V t f) (s : ℝ) :
    Reads V (fun i => t i + s) (fun x => f (s + x)) := by
  intro A ε hε
  filter_upwards [h (|s| + A) ε hε] with k hk
  filter_upwards [hk] with i hi x y hx hy
  rw [add_assoc, add_assoc]
  exact hi _ _ ((abs_add_le _ _).trans (add_le_add le_rfl hx))
    ((abs_add_le _ _).trans (add_le_add le_rfl hy))

theorem unique (h : Reads V t f) (h' : Reads V t g) : f = g := by
  funext x
  by_contra hn
  have hp := half_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
  obtain ⟨_, hv, hw⟩ := ((h |x| _ hp).and (h' |x| _ hp)).exists
  obtain ⟨i, hi, hi'⟩ := (hv.and hw).exists
  have ha := abs_lt.mp (hi x x le_rfl le_rfl)
  have hb := abs_lt.mp (hi' x x le_rfl le_rfl)
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · rw [abs_of_neg (sub_neg.mpr hlt)] at ha hb
    linarith
  · rw [abs_of_pos (sub_pos.mpr hgt)] at ha hb
    linarith

/-- A downward discrepancy at a fixed angle persists at every smaller angle. -/
private theorem lower
    (ho : ∀ i j : ℕ, i ≤ j → ∀ x y, V j x y ≤ V i x y)
    (hs : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧ Reads V (t ∘ σ ∘ τ) f)
    (A : ℝ) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ i in atTop, ∀ x y : ℝ, |x| ≤ A → |y| ≤ A →
      -ε < V k (t i + x) (t i + y) - (f x + f y) / 2 := by
  by_contra h
  obtain ⟨σ, hσ, hb⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  obtain ⟨τ, _, hτ⟩ := hs σ hσ
  obtain ⟨j, hj, hlim⟩ := ((eventually_ge_atTop k).and (hτ A ε hε)).exists
  obtain ⟨n, hn⟩ := hlim.exists
  apply hb (τ n)
  intro x y hx hy
  exact (abs_lt.mp (hn x y hx hy)).1.trans_le (sub_le_sub (ho k j hj _ _) le_rfl)

/-- To rule out upward discrepancies, first pick one late realization
per angle. A fixed larger angle dominates the entire tail of this sequence. -/
private theorem upper
    (ho : ∀ i j : ℕ, i ≤ j → ∀ x y, V j x y ≤ V i x y)
    (hs : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧ Reads V (t ∘ σ ∘ τ) f)
    (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ᶠ i in atTop, ∀ x y : ℝ, |x| ≤ A → |y| ≤ A →
      V k (t i + x) (t i + y) - (f x + f y) / 2 < ε := by
  by_contra h
  choose σ hσ hb using fun k =>
    ((eventually_ge_atTop k).and_frequently (not_eventually.mp (not_exists.mp h k))).exists
  obtain ⟨τ, hτ, ht⟩ := hs σ (tendsto_atTop_mono hσ tendsto_id)
  obtain ⟨j, hj⟩ := (ht A ε hε).exists
  obtain ⟨n, hn, hv⟩ := ((hτ.eventually_ge_atTop j).and hj).exists
  apply hb (τ n)
  intro x y hx hy
  exact (sub_le_sub (ho j _ hn _ _) le_rfl).trans_lt (abs_lt.mp (hv x y hx hy)).2

theorem of_subsequences
    (ho : ∀ i j : ℕ, i ≤ j → ∀ x y, V j x y ≤ V i x y)
    (hs : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧ Reads V (t ∘ σ ∘ τ) f) :
    Reads V t f := by
  intro A ε hε
  obtain ⟨j, hj⟩ := upper ho hs A hε
  filter_upwards [eventually_ge_atTop j] with k hk
  filter_upwards [lower ho hs A hε k, hj] with i hl hu x y hx hy
  exact abs_lt.mpr ⟨hl x y hx hy,
    (sub_le_sub (ho j k hk _ _) le_rfl).trans_lt (hu x y hx hy)⟩

end Reads

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
