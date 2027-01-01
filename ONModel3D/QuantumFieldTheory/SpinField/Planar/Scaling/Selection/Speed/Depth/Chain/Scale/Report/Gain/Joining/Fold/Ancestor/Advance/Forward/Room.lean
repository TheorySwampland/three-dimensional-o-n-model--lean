module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Horizon.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Pushed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Select a panel after fixing the two truncation costs. Every cylinder in the requested window uses the same panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward

open Filter Asymptotics Real
open Meet (window PositiveScale)
open Shift.Scale (Bounded Rapid panel radius)
open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical

variable {l : Filter ℕ} {a : ℕ → ℝ} {R S j : ℕ → ℕ} {B M P : ℕ} {c : ℝ}

theorem ceiling (ha : PositiveScale l a) {f : ℕ → ℕ}
    (h : Bounded l a (fun s => (f s:ℝ))) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ᶠ s in l, f s ≤ radius a M s := by
  obtain ⟨u,_,hu⟩ := h
  refine ⟨⌈u⌉₊+1,by omega,?_⟩
  filter_upwards [hu,ha.large] with s hs hz
  have hh : u ≤ ((⌈u⌉₊+1:ℕ):ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  exact Nat.cast_le.mp (hs.2.trans ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh
    (zero_le_one.trans hz))).trans (Nat.le_ceil _)))

theorem space (ha : PositiveScale l a)
    (hs : ∀ U : ℕ, ∀ᶠ s in l, radius a U s ≤ S (j s)) (M P : ℕ) :
    ∀ᶠ s in l, Horizon.outer a M P s ≤ S (j s) := by
  obtain ⟨D,_,hd⟩ := ceiling ha (Horizon.outer_bound ha M P)
  exact (hd.and (hs D)).mono fun _ h => h.1.trans h.2

theorem room (ha : PositiveScale l a) (B m P : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ᶠ s in l, ∀ n ≤ radius a B s,
      combine n m ≤ panel a M s/2 ∧ n ≤ panel a M s/4 ∧
      P*(1+combine n m) ≤ panel a M s/2 := by
  have hw := (Shift.Scale.bounded_radius ha B).mul
    (Shift.Scale.constant ha (Nat.cast_nonneg (α := ℝ) (width m)))
  have hc := hw.add (Shift.Scale.constant ha (Nat.cast_nonneg (α := ℝ) m)) ha
  have h : Bounded l a (fun s => (((P+1)*(1+combine (radius a B s) m):ℕ):ℝ)) := by
    simpa only [combine,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
      (Shift.Scale.constant ha (Nat.cast_nonneg (α := ℝ) (P+1))).mul
        ((Shift.Scale.constant ha zero_le_one).add hc ha)
  obtain ⟨M,hM,hh⟩ := ceiling ha h
  refine ⟨M,hM,?_⟩
  filter_upwards [hh] with s hs n hn
  have he : combine n m ≤ combine (radius a B s) m :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _
  have h₀ := (Nat.mul_le_mul_left (P+1) (Nat.add_le_add_left he 1)).trans hs
  rw [Nat.add_mul,one_mul] at h₀
  unfold panel
  have := le_combine n m
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward
end
