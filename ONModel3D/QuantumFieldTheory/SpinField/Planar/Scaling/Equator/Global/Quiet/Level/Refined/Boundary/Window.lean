module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Boundary.Strip
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! A product of strip projections reads a signed list of
windows. Intersecting a window with any region preserves
membership of every surviving index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Boundary

open Finset
open Refined.Valuation

variable {ι : Type*} [DecidableEq ι]
    {p q : Grid ι} {a : Strips ι} {i j : ι} {S T U E A B X : Finset ι}
    {f g : Finset ι → ℝ} {d k l : ℕ}

abbrev Window := Slot × Slot × Slot

def windows (p : Grid ι) : Finset Window := slots p.x ×ˢ slots p.y ×ˢ slots p.z

def sign (w : Window) : ℝ := coefficient w.1 * (coefficient w.2.1 * coefficient w.2.2)

def keep (p : Grid ι) (w : Window) (S : Finset ι) : Finset ι :=
  band p.z w.2.2 (band p.y w.2.1 (band p.x w.1 S))

variable {w : Window}

theorem abs_sign (w : Window) : |sign w| = 1 := by
  rw [sign,abs_mul,abs_mul,abs_coefficient,abs_coefficient,abs_coefficient,one_mul,one_mul]

theorem expand (p : Grid ι) (f : Finset ι → ℝ) (S : Finset ι) :
    p.project f S = ∑ w ∈ windows p, sign w * f (keep p w S) := by
  simp only [Grid.project,projection,windows,sum_product,sign,keep,mul_sum,mul_assoc]

theorem keep_subset (p : Grid ι) (w : Window) (S : Finset ι) : keep p w S ⊆ S :=
  (band_subset ..).trans ((band_subset ..).trans (band_subset ..))

theorem keep_x (h : i ∈ keep p w S) : i ∈ band p.x w.1 S :=
  band_subset _ _ _ (band_subset _ _ _ h)

theorem keep_y (h : i ∈ keep p w S) : i ∈ band p.y w.2.1 (band p.x w.1 S) :=
  band_subset _ _ _ h

theorem keep_mem : i ∈ keep p w S ↔ i ∈ S ∧ i ∈ keep p w {i} := by
  unfold keep
  rw [band_mem,band_mem (S := band p.y w.2.1 (band p.x w.1 {i})),
    band_mem (S := band p.x w.1 S),band_mem (S := band p.x w.1 {i}),
    band_mem (S := S)]
  simp only [and_assoc]

theorem close (h : i ∈ keep p w S) (k : j ∈ keep p w T) : ¬p.separated i j :=
  fun hn => hn ⟨close_of_band (keep_x h) (keep_x k),close_of_band (keep_y h) (keep_y k),
    close_of_band h k⟩

def localList (k : ℕ × ℕ × ℕ) (d : ℕ) : Finset Window :=
  near k.1 d ×ˢ near k.2.1 d ×ˢ near k.2.2 d

theorem card_localList (k : ℕ × ℕ × ℕ) (d : ℕ) : (localList k d).card ≤ (4*d+5)^3 := by
  rw [localList,card_product,card_product,show (4*d+5)^3 = (4*d+5)*((4*d+5)*(4*d+5)) by ring]
  exact Nat.mul_le_mul (card_near ..) (Nat.mul_le_mul (card_near ..) (card_near ..))

def nearby (p : Grid ι) (k : ℕ × ℕ × ℕ) (d : ℕ) (i : ι) : Prop :=
  (p.x.label i ≤ k.1+d ∧ k.1 ≤ p.x.label i+d) ∧
  (p.y.label i ≤ k.2.1+d ∧ k.2.1 ≤ p.y.label i+d) ∧
  (p.z.label i ≤ k.2.2+d ∧ k.2.2 ≤ p.z.label i+d)

theorem local_of_keep {k : ℕ × ℕ × ℕ} (hi : i ∈ keep p w S) (h : nearby p k d i) :
    w ∈ localList k d :=
  mem_product.mpr ⟨near_of_band (keep_x hi) h.1.1 h.1.2,mem_product.mpr
    ⟨near_of_band (keep_y hi) h.2.1.1 h.2.1.2,near_of_band hi h.2.2.1 h.2.2.2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Boundary
