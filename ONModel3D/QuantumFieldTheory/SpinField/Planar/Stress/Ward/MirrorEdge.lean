module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.CrossEdge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick.Double

/-! An edge of the doubled magnetic configuration. Its exponent records
whether it crosses the sphere and how many distinguished endpoints it uses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace Insertion.Wick

open Finset Parity Radial Geometry
open Scaling.Collision (powerKernel)

variable {n : ℕ} {a : Fin n} {e : Equiv.Perm (Fin n)} {y : Config 2 n}
    {x : Point 2} {Δ r : ℝ}

def firstCopy (n : ℕ) : Finset (Fin (n+n)) := univ.image (Fin.castAdd n)

def nearPair (a : Fin n) : Finset (Fin (n+n)) := {a.castAdd n, Fin.natAdd n a}

theorem firstCopy_card (n : ℕ) : (firstCopy n).card = n := by
  have hi : Function.Injective (Fin.castAdd n : Fin n → Fin (n+n)) :=
    fun _ _ h => Fin.ext (congrArg (fun k : Fin (n+n) => k.val) h)
  rw [firstCopy, card_image_of_injective _ hi, card_univ, Fintype.card_fin]

private theorem copies_ne (i j : Fin n) : i.castAdd n ≠ Fin.natAdd n j := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  omega

theorem nearPair_card (a : Fin n) : (nearPair a).card = 2 :=
  card_pair (copies_ne _ _)

private theorem flag_first (i : Fin n) : flag (firstCopy n) (i.castAdd n) = 1 :=
  ite_eq_left (mem_image_of_mem _ (mem_univ i))

private theorem flag_second (i : Fin n) : flag (firstCopy n) (Fin.natAdd n i) = 0 := by
  refine ite_eq_right ?_
  rintro h
  obtain ⟨j, _, he⟩ := mem_image.mp h
  exact copies_ne j i he

private theorem near_first (a i : Fin n) :
    flag (nearPair a) (i.castAdd n) = if i = a then 1 else 0 := by
  simp only [flag, nearPair, mem_insert, mem_singleton, copies_ne, or_false]
  simp

private theorem near_second (a i : Fin n) :
    flag (nearPair a) (Fin.natAdd n i) = if i = a then 1 else 0 := by
  simp only [flag, nearPair, mem_insert, mem_singleton, Ne.symm (copies_ne a i), false_or]
  simp

def doubledPrice (Δ : ℝ) (e : Equiv.Perm (Fin n)) (y : Config 2 n) :=
  Fin.append (pricedVertex Δ e y) (pricedVertex Δ e y)

theorem doubledPrice_nonneg (Δ : ℝ) (e : Equiv.Perm (Fin n)) (y : Config 2 n)
    (i : Fin (n+n)) : 0 ≤ doubledPrice Δ e y i := by
  cases i using Fin.addCases <;> simp only [doubledPrice, Fin.append_left, Fin.append_right] <;>
    exact priced_nonneg _ _ _ _

private theorem pair_price (hΔ : 0 < Δ) (e : Equiv.Perm (Fin n)) (y : Config 2 n)
    {i j : Fin n} (h : i ≠ j) :
    radius (y i - y j) ^ (-2*Δ) ≤ pricedVertex Δ e y i * pricedVertex Δ e y j :=
  (magnetic_pair Δ e y h).trans
    (mul_le_mul (magneticVertex_le hΔ _ _ _) (magneticVertex_le hΔ _ _ _)
      (magneticVertex_nonneg _ _ _ _) (priced_nonneg _ _ _ _))

theorem mirror_edge (hΔ : 0 < Δ) (hr : 0 < r)
    (ha : Nearest x y a) (he : Last e a) (hy : Function.Injective y)
    (hd : ∀ i, 2 ≤ r * radius (y i - x)) (i j : Fin (n+n)) (hij : i < j) :
    let z := magnify r (x, y)
    factors Δ r z i * factors Δ r z j * powerKernel Δ (doubled z i) (doubled z j) ≤
      (r ^ (2 * Δ)) ^ edge (firstCopy n) (nearPair a) i j *
        (doubledPrice Δ e y i * doubledPrice Δ e y j) := by
  have hn (i : Fin n) : y i - x ≠ 0 := by
    intro hi
    have hh := hd i
    rw [hi] at hh
    norm_num [radius] at hh
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [factors, doubled, powerKernel, doubledPrice, Fin.append_left, Fin.append_right,
      Function.comp_apply, magnify, interaction_radius, edge, flag_first, flag_second,
      near_first, near_second, ite_true, one_ne_zero, ite_false, zpow_zero, one_mul]
  · rw [outer_edge Δ hr, sub_sub_sub_cancel_right]
    exact pair_price hΔ e y fun h => hij.ne (congrArg (Fin.castAdd n) h)
  · exact cross_edge_price hΔ hr ha he hy hd _ _
  · simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij
    omega
  · rw [inner_edge Δ hr (hn _) (hn _), sub_sub_sub_cancel_right]
    exact pair_price hΔ e y fun h => hij.ne (congrArg (Fin.natAdd n) h)

def magneticCount (Δ : ℝ) (n : ℕ) : ℝ :=
  count n * (((2:ℝ) ^ (2 * Δ)) ^ 2) ^ n

theorem magneticCount_pos (Δ : ℝ) (n : ℕ) : 0 < magneticCount Δ n := by
  have h := count_pos n
  unfold magneticCount
  positivity

theorem product_price (Δ : ℝ) (e : Equiv.Perm (Fin n)) (y : Config 2 n) :
    (∏ i, ((Fintype.card (Fin (n+n)) : ℝ) + 1) * doubledPrice Δ e y i) =
      (magneticCount Δ n * magneticWeight Δ e y) ^ 2 := by
  rw [Fintype.card_fin, Fin.prod_univ_add]
  simp only [doubledPrice, Fin.append_left, Fin.append_right, pricedVertex,
    Finset.prod_mul_distrib, Fin.prod_const, magneticCount, magneticWeight, count, sq]
  ring

end Insertion.Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
