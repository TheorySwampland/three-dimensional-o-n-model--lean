module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bound along every admissible sequence is uniform throughout
a logarithmic interval and a polynomial range of spatial radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window

open Asymptotics Filter Meet Meet.Green Meet.Trajectory
open scoped Classical Topology

variable {A : Type} {l : Filter ℕ} {a : ℕ → ℝ} {u : ℕ → ℝ} {N : ℕ}

theorem consume (ha : PositiveScale l a) (h : u =O[l] fun s => a s^(N+1)) :
    ∀ᶠ s in l, |u s| ≤ a s^N := by
  obtain ⟨C,_,hc⟩ := h.exists_pos
  have ht := ha.zero.const_mul C
  rw [mul_zero] at ht
  filter_upwards [ha.pos,hc.bound,ht.eventually_le_const one_pos] with s hs hb ht
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (pow_pos hs _).le,pow_succ,mul_left_comm] at hb
  exact hb.trans (mul_le_of_le_one_right (pow_pos hs _).le ht)

theorem uniform (ha : PositiveScale l a)
    {P : ℕ → ℤ → ∀ M : ℕ, ((↥(box M) → A) → ℝ) → Prop}
    (h : ∀ i : Position l a, ∀ L : ℕ → ℕ, Slow l a (fun s => (L s:ℝ)) →
      ∀ f : ∀ s, (↥(box (L s)) → A) → ℝ, (∀ᶠ s in l, ∀ x, |f s x| ≤ 1) →
      ∀ᶠ s in l, P s (i.val s) (L s) (f s)) (B : ℕ) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
    ∀ M : ℕ, (M:ℝ) ≤ window a s^B →
    ∀ f : (↥(box M) → A) → ℝ, (∀ x, |f x| ≤ 1) → P s i M f := by
  let Q (s : ℕ) (i : ℤ) (M : ℕ) (f : (↥(box M) → A) → ℝ) :=
    (i.natAbs:ℝ) ≤ B*window a s ∧ (M:ℝ) ≤ window a s^B ∧ ∀ x, |f x| ≤ 1
  have sel (s : ℕ) : ∃ (i : ℤ) (M : ℕ) (f : (↥(box M) → A) → ℝ),
      (1 ≤ window a s → Q s i M f) ∧
      (P s i M f → ∀ j R g, Q s j R g → P s j R g) := by
    by_cases bad : ∃ j R g, Q s j R g ∧ ¬ P s j R g
    · obtain ⟨j,R,g,hg,hb⟩ := bad
      exact ⟨j,R,g,fun _ => hg,fun hp => (hb hp).elim⟩
    refine ⟨0,0,0,fun hw => ?_,fun _ j R g hq => Classical.byContradiction fun hh => bad ⟨j,R,g,hq,hh⟩⟩
    have hw' := zero_le_one.trans hw
    exact ⟨by simpa using mul_nonneg (Nat.cast_nonneg B) hw',
      by simpa using pow_nonneg hw' B,fun _ => by simp⟩
  choose i M f hs using sel
  have hv := ha.large.mono fun s h => (hs s).1 h
  let j : Position l a := ⟨i,B,Nat.cast_nonneg _,hv.mono fun _ h => h.1⟩
  have hM : Slow l a (fun s => (M s:ℝ)) :=
    Taylor.slow_of_poly ha (D := B) (IsBigO.of_norm_eventuallyLE
      (hv.mono fun s h => by simpa only [Real.norm_natCast] using h.2.1))
  filter_upwards [h j M hM f (hv.mono fun _ h => h.2.2)] with s hp k hk R hr g hg
  exact (hs s).2 hp k R g ⟨hk,hr,hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
end
