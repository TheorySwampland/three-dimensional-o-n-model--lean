module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Potential
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Cut
import Mathlib.Tactic.Ring

/-! A maximizing site may depend on the row and the moment order.
The loss in summing over all locations is at most the cubic box volume. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

open Restart.Layer
open Reading.Orbit renaming weight → stageWeight

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}

open Recovery.Layer.Band.Tree (combine)

variable {u : ℕ → Site → regular hk} {p : ℕ}

def increment (u : ℕ → Site → regular hk) (n : ℕ) (x : Site) :=
  u (n+1) x - u n x

theorem increment_zero (hz : ∀ n x, x ∉ box (combine n r) → u n x = 0)
    (n : ℕ) (x : Site) (hx : x ∉ box (combine (n+1) r)) : increment u n x = 0 := by
  have hl : box (combine n r) ⊆ box (combine (n+1) r) :=
    Critical.Cut.box_subset ((fine_mono r).monotone (Nat.le_succ n))
  rw [increment,hz _ x hx,hz _ x (fun h => hx (hl h)),sub_self]

theorem all_increments (hz : ∀ n x, x ∉ box (combine n r) → u n x = 0)
    (hc : ∀ x : ℕ → Site, Small (fun n => u (n+1) (x n) - u n (x n)))
    (d : ℕ) (hp : 2 ≤ p) :
    Summable fun a : ℕ × Site => stageWeight d a.1 * moment p (increment u a.1 a.2) := by
  let B (n : ℕ) := box (combine (n+1) r)
  have hm (n : ℕ) : ∃ x : Site, ∀ y ∈ B n, moment p (increment u n y) ≤
      moment p (increment u n x) := by
    obtain ⟨x,_,hx⟩ := exists_max_image (insert 0 (B n))
      (fun y => moment p (increment u n y)) (insert_nonempty ..)
    exact ⟨x, fun y hy => hx y (mem_insert_of_mem hy)⟩
  choose x hx using hm
  have hv (n : ℕ) (y : Site) (hy : y ∉ B n) : stageWeight d n * moment p (increment u n y) = 0 := by
    rw [increment_zero hz n y hy,moment_zero,mul_zero]
  have hn (n : ℕ) (y : Site) : 0 ≤ stageWeight d n * moment p (increment u n y) :=
    mul_nonneg (zero_le_one.trans (weight_one ..)) (moment_nonneg ..)
  refine (summable_prod_of_nonneg fun a => hn a.1 a.2).mpr
    ⟨fun n => summable_of_ne_finset_zero (hv n),?_⟩
  refine Summable.of_nonneg_of_le (fun n => tsum_nonneg (hn n)) ?_
    ((hc x p hp (3+d)).mul_left (8 * ((width r : ℝ)+r+1)^3))
  intro n
  rw [tsum_eq_sum (hv n)]
  refine (sum_le_card_nsmul _ _ (stageWeight d n * moment p (increment u n (x n)))
    (fun y hy => mul_le_mul_of_nonneg_left (hx n y hy)
      (zero_le_one.trans (weight_one ..)))).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (window (n := n) (m := r) (Subset.refl (B n))) (hn n (x n))).trans_eq ?_
  unfold increment stageWeight
  rw [pow_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
