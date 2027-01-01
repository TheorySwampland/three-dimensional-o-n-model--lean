module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Forward.Direct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix the price before choosing the precision and fit both observation panels in the available box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Filter Asymptotics Real
open Meet (window PositiveScale)
open Shift.Scale (Bounded Rapid panel radius factor)
open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Advance.Forward (span enough decays growth central_discount)
open scoped Topology Classical

variable {l : Filter ℕ} {a : ℕ → ℝ} {R S : ℕ → ℕ} {B M P : ℕ} {c : ℝ}

def tolerance (a : ℕ → ℝ) (E : ℝ) (s : ℕ) := exp (-(E*window a s))

theorem tolerance_pos (a : ℕ → ℝ) (E : ℝ) (s : ℕ) : 0 < tolerance a E s :=
  exp_pos _

theorem pay (ha : PositiveScale l a) {G : ℕ → ℝ} (h : Bounded l a G)
    {E : ℝ} (hE : 0 ≤ E) :
    ∃ D ≥ (0:ℝ), ∀ᶠ s in l, G s*tolerance a D s ≤ tolerance a E s := by
  obtain ⟨C,hC,hg⟩ := h
  refine ⟨C+E,add_nonneg hC hE,?_⟩
  filter_upwards [hg,ha.large] with s hs _
  refine (mul_le_mul_of_nonneg_right hs.2 (tolerance_pos ..).le).trans_eq ?_
  unfold tolerance
  rw [← exp_add]
  congr 1
  ring

theorem fine_bound (ha : PositiveScale l a)
    {n : ℕ → ℕ} (hn : Bounded l a (fun s => (n s:ℝ))) (m : ℕ) :
    Bounded l a (fun s => (combine (n s) m:ℝ)) := by
  simpa only [combine,Nat.cast_add,Nat.cast_mul] using
    (hn.mul (Shift.Scale.constant ha (Nat.cast_nonneg (α := ℝ) (width m)))).add
      (Shift.Scale.constant ha (Nat.cast_nonneg (α := ℝ) m)) ha

theorem fine_fit (ha : PositiveScale l a)
    (hS : ∀ U : ℕ, ∀ᶠ s in l, radius a U s ≤ S s) (M m : ℕ) :
    ∀ᶠ s in l, combine (panel a M s) m ≤ S s := by
  obtain ⟨U,_,h⟩ := Advance.Forward.ceiling ha
    (fine_bound ha (Shift.Scale.panel_bound ha M) m)
  exact (h.and (hS U)).mono fun _ hs => hs.1.trans hs.2

theorem room_time (ha : PositiveScale l a)
    (hr : window a =o[l] fun s => (R s:ℝ)) (hM : 1 ≤ M) :
    ∀ᶠ s in l, 0 < R s := by
  filter_upwards [enough (j := id) ha hr hM (1:ℕ)] with s hs
  exact lt_of_lt_of_le zero_lt_one ((Nat.cast_le.mp hs).trans (min_le_left ..))

theorem quadratic (ha : PositiveScale l a) (hB : 1 ≤ B) :
    ∀ᶠ s in l, window a s ^ 2 ≤ (radius a B s:ℝ) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 2
    (show 0 < (B:ℝ) from Nat.cast_pos.mpr hB)).comp_tendsto ha.window_top
  filter_upwards [h.bound one_pos] with s hs
  change ‖window a s^2‖ ≤ 1 * ‖exp (B*window a s)‖ at hs
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (exp_pos _).le,one_mul] at hs
  exact hs.trans (Nat.le_ceil _)

theorem final_price (ha : PositiveScale l a) (C : ℝ) (hC : 0 ≤ C) (p : ℕ) :
    ∃ E ≥ (0:ℝ), ∀ᶠ s in l, factor a C s ^ 16 * tolerance a E s ≤ a s ^ p := by
  obtain ⟨E,hE,he⟩ := pay ha ((Shift.Scale.positive l a hC).pow 16)
    (Nat.cast_nonneg (α := ℝ) p)
  refine ⟨E,hE,?_⟩
  filter_upwards [he,ha.pos] with s hs hp
  exact hs.trans (Lattice.accuracy hp p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
