module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exponentially large boxes fit on the shortened range.
The location may be chosen by a sequence of bad tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Filter Asymptotics Meet
open Weight (actual)
open Real (exp)
open scoped Classical Topology

variable {S R : ℕ → ℕ} {J w a : ℕ → ℝ} {l g : Filter ℕ}
open Green (Slow)
open Taylor (slow_add slow_const)


open Trajectory (Position)

theorem broad_index (hw : PositiveScale g w) (hj : Common g w J)
    (hs : J ≤ fun s => (cap S s:ℝ)) (hl : l ≤ g) (ha : PositiveScale l a)
    (ho : window a =O[l] fun s => (actual w J s:ℝ))
    {B : ℕ} (hR : ∀ᶠ s in l, (R s:ℝ) ≤ exp (B*window a s)) :
    ∀ᶠ s in l, ∀ i : ℤ, R s ≤ S (Row.index w J s i) := by
  have ht := (Weight.separation hw hj.nonneg hj.room).2.2
  have he := ho.trans_isLittleO (ht.mono hl)
  have hu : ∀ᶠ s in l, 1+(R s:ℝ) ≤ exp (((B:ℝ)+1)*window a s) := by
    filter_upwards [ha.large,hR] with s hs hR
    rw [add_mul,one_mul,Real.exp_add]
    have h₁ : 2 ≤ exp (window a s) := by linarith only [Real.add_one_le_exp (window a s),hs]
    have h₂ : 1 ≤ exp (B*window a s) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hs))
    linarith only [hR,h₂,mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (B*window a s)).le]
  filter_upwards [hu,(he.const_mul_left ((B:ℝ)+1)).bound one_pos,(ht.bound one_pos).filter_mono hl,hj.nonneg.filter_mono hl]
    with s hu he ht hn i
  rw [Real.norm_of_nonneg hn,one_mul] at he ht
  have hv : 1+(R s:ℝ) ≤ exp (cap S s) :=
    hu.trans (Real.exp_le_exp.mpr (((le_abs_self _).trans he).trans (hs s)))
  have h₀ : actual w J s ≤ cap S s :=
    Nat.cast_le.mp (((le_abs_self _).trans ht).trans (hs s))
  unfold Row.index
  split
  · exact (Nat.cast_le (α := ℝ)).mp
      (le_of_add_le_add_left (hv.trans (fits S s i (by omega))))
  have h₁ := fits S s 0 (by simp)
  rw [show move 0 s = s by simp [move]] at h₁
  exact (Nat.cast_le (α := ℝ)).mp (le_of_add_le_add_left (hv.trans h₁))


theorem broad_uniform {A : Type} (ha : PositiveScale l a)
    (B : ℕ) {P : ℕ → ℤ → ∀ M : ℕ, ((↥(box M) → A) → ℝ) → Prop}
    (h : ∀ i : Position l a, ∀ L : ℕ → ℕ, (∀ᶠ s in l, (L s:ℝ) ≤ exp (B*window a s)) →
      ∀ f : ∀ s, (↥(box (L s)) → A) → ℝ, (∀ᶠ s in l, ∀ x, |f s x| ≤ 1) →
      ∀ᶠ s in l, P s (i.val s) (L s) (f s)) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
    ∀ M : ℕ, (M:ℝ) ≤ exp (B*window a s) →
    ∀ f : (↥(box M) → A) → ℝ, (∀ x, |f x| ≤ 1) → P s i M f := by
  let Q (s : ℕ) (i : ℤ) (M : ℕ) (f : (↥(box M) → A) → ℝ) :=
    (i.natAbs:ℝ) ≤ B*window a s ∧ (M:ℝ) ≤ exp (B*window a s) ∧ ∀ x, |f x| ≤ 1
  have sel (s : ℕ) : ∃ (i : ℤ) (M : ℕ) (f : (↥(box M) → A) → ℝ),
      (1 ≤ window a s → Q s i M f) ∧
      (P s i M f → ∀ j R g, Q s j R g → P s j R g) := by
    by_cases bad : ∃ j R g, Q s j R g ∧ ¬ P s j R g
    · obtain ⟨j,R,g,hg,hb⟩ := bad
      exact ⟨j,R,g,fun _ => hg,fun hp => (hb hp).elim⟩
    refine ⟨0,0,0,fun hw => ?_,fun _ j R g hq => Classical.byContradiction fun hh => bad ⟨j,R,g,hq,hh⟩⟩
    have hw' := zero_le_one.trans hw
    exact ⟨by simpa using mul_nonneg (Nat.cast_nonneg B) hw',
      by simpa using (Real.exp_pos (B*window a s)).le,fun _ => by simp⟩
  choose i M f hs using sel
  have hv := ha.large.mono fun s h => (hs s).1 h
  let j : Position l a := ⟨i,B,Nat.cast_nonneg _,hv.mono fun _ h => h.1⟩
  filter_upwards [h j M (hv.mono fun _ h => h.2.1) f (hv.mono fun _ h => h.2.2)] with s hp k hk R hr g hg
  exact (hs s).2 hp k R g ⟨hk,hr,hg⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
