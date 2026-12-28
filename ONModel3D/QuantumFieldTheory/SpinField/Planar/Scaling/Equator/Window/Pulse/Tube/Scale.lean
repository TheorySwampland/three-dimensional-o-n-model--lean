module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Cut
public import UniqueCFT.Entropy.Strip.Rate
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual straight-arm entropy in physical coordinates. The strip
term cancels in the defect, so only lattice contact information is
required in the one-sided comparison with a cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord
open UniqueCFT.Entropy.PulseWord.Path Filter Real Set
open scoped ENNReal Topology

def arm (S : Finset Site → ℝ) (v s : ℝ) := excess S (exp s) (exp s * v)

def reading (S : Finset Site → ℝ) (s : ℝ) := exp s * stripGap S (2 * exp s)

variable {S : Finset Site → ℝ} {b C d x y s h : ℝ}

theorem arm_eq (hs : StripEntropy S b) (v s : ℝ) :
    arm S v s = Sweep.cost S (exp s) (exp s * v) - diskCost S (exp s) -
      exp s * v * stripRate S (2 * exp s) := by
  rw [stripRate_eq_lineRate hs.submod hs.translate hs.nonneg hs.site (exp_pos s).le]
  rfl

theorem contact_eq (hs : StripEntropy S b) (hx : 0 ≤ x) (hy : 0 ≤ y) (s : ℝ) :
    contact S (exp s) (exp s * x) (exp s * y) =
      arm S x s + arm S y s - arm S (x + y) s := by
  rw [contact_eq_defect hs.translate _ (by positivity) (by positivity), ← mul_add]
  rfl

theorem arm_mono (hs : StripEntropy S b) (s : ℝ) :
    MonotoneOn (fun v => arm S v s) (Ici 0) := by
  intro x hx y _ hxy
  have hx' : 0 ≤ x := hx
  have hm := sub_nonneg.mpr hxy
  have hu := contact_le_excess hs.submod hs.translate hs.nonneg (exp s)
    (show 0 ≤ exp s * (y - x) by positivity) (show 0 ≤ exp s * x by positivity)
  rw [contact_eq hs hm hx', sub_add_cancel] at hu
  change _ ≤ arm S (y - x) s at hu
  linarith only [hu]

theorem arm_concave (hs : StripEntropy S b) (s : ℝ) :
    ConcaveOn ℝ (Ici 0) (fun v => arm S v s) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy u v hu hv huv
  have h₁ : exp s * x ∈ Ici 0 := mul_nonneg (exp_pos _).le hx
  have h₂ : exp s * y ∈ Ici 0 := mul_nonneg (exp_pos _).le hy
  have hle := (excess_concave hs.submod hs.translate hs.nonneg (exp s)).2 h₁ h₂ hu hv huv
  simp only [arm, smul_eq_mul] at hle ⊢
  rw [show exp s * (u * x + v * y) = u * (exp s * x) + v * (exp s * y) by ring]
  exact hle

theorem nonneg (hs : StripEntropy S b) (he : BufferedExterior S C d) (s : ℝ) :
    0 ≤ reading S s :=
  mul_nonneg (exp_pos _).le (stripGap_nonneg (hs.bddAbove he) (by positivity))

theorem bound (hs : StripEntropy S b) (he : BufferedExterior S C d)
    (hp : SeparatedStrips S C d) : ∀ᶠ s in atTop, reading S s ≤ C / 2 := by
  filter_upwards [(tendsto_exp_atTop.const_mul_atTop (two_pos : (0 : ℝ) < 2)).eventually_ge_atTop d]
    with s h
  refine (mul_le_mul_of_nonneg_left (hs.gap_le he hp (by positivity : 0 < 2 * exp s) h)
    (exp_pos _).le).trans_eq ?_
  field_simp

/-- The extended lower limit permits an unbounded sequence of
lattice contact readings. Only fixed straight lengths are compared. -/
def Contact (S : Finset Site → ℝ) (t : ℕ → ℝ) (d : Path → Path → ℝ≥0∞) (h : ℝ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    ((d (flats m) (flats n)).toReal : EReal) ≤
      liminf (fun j => (contact S (exp (t j)) (exp (t j) * (4 * h * m))
        (exp (t j) * (4 * h * n)) : EReal)) atTop

theorem Contact.straight {t : ℕ → ℝ} {f : Path → Path → ℝ≥0∞}
    (a : Contact S t f h) (hs : StripEntropy S b) (hh : 0 < h) :
    StraightBound f (fun j v => arm S v (t j)) h := by
  intro m n hm hn δ hδ
  have hlt := (EReal.coe_lt_coe_iff.mpr
    (sub_lt_self (f (flats m) (flats n)).toReal hδ)).trans_le (a m n hm hn)
  filter_upwards [eventually_lt_of_lt_liminf hlt] with j hj
  have hv := EReal.coe_lt_coe_iff.mp hj
  rw [contact_eq hs (by positivity) (by positivity), ← mul_add, ← Nat.cast_add] at hv
  exact (sub_lt_iff_lt_add.mp hv).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube
end
