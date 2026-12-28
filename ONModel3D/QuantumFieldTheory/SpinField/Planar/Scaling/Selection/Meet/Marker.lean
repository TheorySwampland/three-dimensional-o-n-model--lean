module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Stationary
import Mathlib.Tactic.Linarith

/-! A common family of last rings suffices for the stationary word
substitution, the subproduct bounds and recovery of the ordinary moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker

open Filter Finset

open Asymptotics Real WordJet

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {a : ι → ℝ} {t : ι → Table} {z : ι → ℝ}
    {y : ι → E} {w : ι → ℝ} {M D : ℕ} {L B K c : ℝ}
    {p : ι → FormalMultilinearSeries ℝ E ℝ}

/-- Last-ring data for a single word on the common depth. Word length
is logarithmic, the alphabet and all positions can vary with the visit.
Variation involves only unconditioned terminal laws and local records. -/
structure Word (l : Filter ι) (a : ι → ℝ) (D : ℕ) (t : ι → Table)
    (z : ι → ℝ) (L B K c : ℝ) : Prop where
  base : 1 ≤ B
  cost : 0 ≤ K
  length : ∀ᶠ s in l, ((t s).legs.card : ℝ) ≤ L * window a s
  recovery : ∀ᶠ s in l, Restored (t s) (z s) (depth a D s) B K c
  actual : ∀ᶠ s in l, Subword (t s).atoms (t s).q (t s).legs
    (fun x i => |PowerSeries.coeff 0 ((t s).leg x i).f|) (2*B)
  moments : ∀ m d : ℕ, ∀ᶠ s in l, (t s).moment m (√(a s))⁻¹ d * a s ≤ 1
  variation : ∀ A : ℕ, ∀ᶠ m in atTop, (fun s => (t s).variation m) =O[l] fun s => a s ^ A

theorem Word.terminal (h : Word l a D t z L B K c) : Window l a t L (2*B) where
  one := by linarith only [h.base]
  length := h.length
  second := (h.recovery.and h.actual).mono fun _ hs => hs.1.second h.base hs.2
  moment := h.moments
  variation := h.variation

theorem Word.accurate (h : Word l (scale y w M) D t z L B K c)
    (hs : Small l y w) (hw : ∀ᶠ s in l, 0 < w s) (hM : 0 < M)
    (hp : ∀ j, ∀ᶠ s in l, term p j y s = (t s).term j) (R : ℕ) :
    ∀ᶠ m in atTop, (fun s => jet p m y s - (t s).prediction)
      =O[l] fun s => scale y w M s ^ R :=
  WordJet.stationary h.terminal hs hw hM hp R

/-- The coefficient of the logarithmic length cost is independent of the
depth multiple D and the order used by the actual expansion. -/
theorem Word.recover (h : Word l a D t z L B K c) :
    (fun s => (t s).prediction - z s) =O[l]
      fun s => exp (L * log (2*B*(1+K)) * window a s - c * depth a D s) := by
  have hb : 1 ≤ 2*B*(1+K) := one_le_mul_of_one_le_of_one_le
    (by linarith only [h.base]) (le_add_of_nonneg_right h.cost)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [h.length, h.recovery] with s hl hr
  have hu := mul_le_mul_of_nonneg_right hl (log_nonneg hb)
  rw [mul_right_comm L] at hu
  rw [Real.norm_eq_abs]
  apply hr.ordinary.trans
  rw [sub_eq_add_neg, Real.exp_add, neg_mul, ← Real.exp_log
    (show 0 < 2*B*(1+K) from zero_lt_one.trans_le hb), ← Real.exp_natCast_mul,
    Real.log_exp]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) (exp_pos _).le

/-- At every sufficiently large fixed depth multiple the expanded word
recovers its genuine stationary magnetic moment to arbitrary prescribed
accuracy. The final order may be chosen after the depth multiple. -/
theorem ordinary {T : ℕ → ι → Table} {P : ℕ → ι → FormalMultilinearSeries ℝ E ℝ}
    (h : ∀ᶠ D in atTop, Word l (scale y w M) D (T D) z L B K c)
    (hc : 0 < c) (hs : Small l y w) (hw : ∀ᶠ s in l, 0 < w s) (hM : 0 < M)
    (hp : ∀ᶠ D in atTop, ∀ j, ∀ᶠ s in l, term (P D) j y s = (T D s).term j)
    (R : ℕ) :
    ∀ᶠ D in atTop, ∀ᶠ m in atTop, (fun s => jet (P D) m y s - z s)
      =O[l] fun s => scale y w M s ^ R := by
  filter_upwards [h, hp, (hs.positive hw hM).gain hc (L * log (2*B*(1+K))) R]
    with D hD hP hR
  filter_upwards [hD.accurate hs hw hM hP R] with m hm
  exact (hm.add (hD.recover.trans hR)).congr_left fun _ => sub_add_sub_cancel _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker
