module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Ribbon
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete

/-!
# A linear cover of the edge tubes

Each of two transverse coordinates chooses the signed face nearest
to the point. The one remaining coordinate is covered by a uniform
grid with spacing d.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

namespace Cross

open Slide (Arm coord)

variable {u w a b d e s : ℕ} {x y : Site} {i j : Arm}

def wallPoint (u : ℕ) (s : Bool) : ℤ := if s then u else -(u : ℤ)

def center (u n d : ℕ) (i j : Arm) (m : ℕ) : Site :=
  fun k => if k = i.1 then wallPoint u i.2 else
    if k = j.1 then wallPoint u j.2 else ((m * d : ℕ) : ℤ) - n

def net (u n d : ℕ) : Finset Site :=
  (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.range (2*n/d + 1))).image
    (fun q : Arm × Arm × ℕ => center u n d q.1 q.2.1 q.2.2)

theorem net_size (u n d : ℕ) (hd : d ≤ n) : (net u n d).card * d ≤ 108 * n := by
  refine (Nat.mul_le_mul_right _ Finset.card_image_le).trans ?_
  simp only [Finset.card_product, Finset.card_univ, Finset.card_range,
    show Fintype.card Arm = 6 by decide]
  rw [mul_assoc 6, mul_assoc 6, add_mul, one_mul]
  have h := Nat.div_mul_le_self (2*n) d
  omega

theorem face_near {z : ℤ} (hu : (u : ℤ) - 1 ≤ |z|)
    (hd : 1 ≤ d) (hz : |z| ≤ ((u + 8*d + 1 : ℕ) : ℤ)) :
    ∃ s, |z - wallPoint u s| ≤ ((10*d : ℕ) : ℤ) := by
  rcases le_total 0 z with hp | hn
  · use true
    rw [abs_of_nonneg hp] at hu hz
    simp only [wallPoint, ite_true, abs_le]
    omega
  · use false
    rw [abs_of_nonpos hn] at hu hz
    simp only [wallPoint, Bool.false_eq_true, ite_false, abs_le]
    omega

theorem grid_near {z : ℤ} {n : ℕ} (hz : |z| ≤ (n : ℤ)) (hd : 0 < d) :
    ∃ m ∈ Finset.range (2*n/d + 1), |z - (((m*d : ℕ) : ℤ) - n)| ≤ ((10*d : ℕ) : ℤ) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  let q := (z + n).toNat
  have hq : (q : ℤ) = z + n := Int.toNat_of_nonneg (by omega)
  refine ⟨q / d, Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right (show q ≤ 2*n by omega))), ?_⟩
  have h := Nat.div_mul_le_self q d
  have h' := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (q / d))
  rw [Nat.succ_mul] at h'
  rw [abs_le]
  omega

private theorem remaining : ∀ i j : Fin 3, i ≠ j → ∃ l : Fin 3, ∀ k, k ≠ i → k ≠ j → k = l :=
  by decide

theorem cover {n : ℕ} (hd : 1 ≤ d) (hn : u + 8*d + 1 ≤ n) (hx : x ∈ ribbon u d) :
    ∃ z ∈ net u n d, ‖x - z‖ ≤ (10 : ℝ) * d := by
  obtain ⟨hm, i, j, hij, hi, hj⟩ := Finset.mem_filter.mp hx
  have hcoord (k : Fin 3) : |x k| ≤ ((u + 8*d + 1 : ℕ) : ℤ) :=
    abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hm k))
  obtain ⟨s, hs⟩ := face_near hi hd (hcoord i)
  obtain ⟨t, ht⟩ := face_near hj hd (hcoord j)
  obtain ⟨l, hl⟩ := remaining i j hij
  obtain ⟨m, hm, hm'⟩ := grid_near ((hcoord l).trans (Int.ofNat_le.mpr hn)) hd
  refine ⟨center u n d (i,s) (j,t) m, Finset.mem_image.mpr
    ⟨((i,s), (j,t), m), Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩⟩, rfl⟩, ?_⟩
  rw [← show ((10*d : ℕ) : ℝ) = (10 : ℝ) * d by push_cast; rfl, ← mem_box_norm]
  refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr (abs_le.mp ?_)
  simp only [Pi.sub_apply, center]
  split
  · subst k
    exact hs
  rename_i hki
  split
  · subst k
    exact ht
  rename_i hkj
  rw [hl k hki hkj]
  exact hm'

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
