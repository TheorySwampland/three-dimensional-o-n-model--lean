module

public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Region
import Mathlib.Tactic

/-! Reindexing the second moment on lattice representatives unifies
the estimates of its center and its two tails. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass

open MeasureTheory Filter High
open Stiffness.Slab (torusKernel)
open LeeYang (mean prior)
open scoped Topology

variable {N L a b d B : ℕ+} {β ρ m h h₀ δ : ℝ} {j : Fin N}

open FixedCenter.Large (prismMap)
open Stiffness.Slab (lift map_lift)
open Displacement (separation)

variable {M : ℕ} [NeZero M] {w : ℕ+} {x : Site}

def subtotal (S : Finset Site) (i : Fin 3) (F : Site → ℝ) :=
  ∑ x ∈ S, (x i : ℝ)^2 * F x

def charge (L : ℕ+) (M : ℕ) :=
  (M:ℝ) * (2 * L.val : ℝ)^3 * ((M:ℝ) * (2 * L.val : ℝ))^2

theorem subtotal_le {S : Finset Site} (hw : w.val ≤ 2 * L.val) (hs : S ⊆ region w M)
    {ε : ℝ} (hε : 0 ≤ ε) {F : Site → ℝ} (hf : ∀ x ∈ S, |F x| ≤ ε) (i : Fin 3) :
    |subtotal S i F| ≤ charge L M * ε := by
  have hc := (Nat.cast_le.mpr (Finset.card_le_card hs)).trans (region_card M hw)
  have ht (x : Site) (hx : x ∈ S) : |(x i : ℝ)^2 * F x| ≤
      ((M:ℝ) * (2 * L.val : ℝ))^2 * ε := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (region_coord hw (hs hx) i) _)
      (hf x hx) (abs_nonneg _) (sq_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ht).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, charge, mul_assoc _ (_^2) ε]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem moment_region (w : ℕ+) (M : ℕ) [NeZero M] (j : Fin N) (β h : ℝ) (i : Fin 3) :
    moment w M j β h i = h^2 / 2 * subtotal (region w M) i (pair j (side M w) w w β h) := by
  have hi : Function.Injective (lift : Shape.Box w M → Site) :=
    Function.LeftInverse.injective (g := prismMap (M*w.val) w.val) map_lift
  rw [moment, subtotal, region, Finset.sum_image hi.injOn]
  refine congrArg (h^2 / 2 * ·) (Finset.sum_congr rfl fun z _ => ?_)
  change _ = _ * torusKernel 0 j β h (prismMap (M*w.val) w.val)
    (prismMap (M*w.val) w.val (lift z))
  rw [map_lift]

theorem subtotal_center {ε : ℝ} (hc : Compared N L (side M L) L L
    (side M (2*L)) (2*L) (2*L) β h ε) (hε : 0 ≤ ε) (j : Fin N) (i : Fin 3) :
    |subtotal (center L) i (pair j (side M L) L L β h) -
      subtotal (center L) i (pair j (side M (2*L)) (2*L) (2*L) β h)| ≤ charge L M * ε := by
  have hf := subtotal_le (L := L) (w := L) (by omega) (center_subset M le_rfl) hε
    (F := fun x => pair j (side M L) L L β h x - pair j (side M (2*L)) (2*L) (2*L) β h x)
    (fun x hx => hc.two _ _ (center_mem.mp hx)) i
  simpa only [subtotal, mul_sub, Finset.sum_sub_distrib] using hf

theorem subtotal_tail (hβ : 0 ≤ β) (hj : j ≠ 0) (hl : L.val ≤ w.val) (hu : w.val ≤ 2 * L.val)
    {ε : ℝ} (hε : 0 ≤ ε) (hf : ∀ z : Torus (side M w) w w,
      (1:ℝ)/2 * L.val ≤ (separation z : ℝ) →
        torusKernel 0 j β h (High.box (side M w) w w) z ≤ ε) (i : Fin 3) :
    |subtotal (region w M) i (pair j (side M w) w w β h) -
      subtotal (center L) i (pair j (side M w) w w β h)| ≤ charge L M * ε := by
  rw [subtotal, subtotal, ← Finset.sum_sdiff (center_subset M hl), add_sub_cancel_right]
  refine subtotal_le hu Finset.sdiff_subset hε (F := pair j (side M w) w w β h) ?_ i
  intro x hx
  obtain ⟨hz,hc⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hz
  change |torusKernel 0 j β h (prismMap (M*w.val) w.val)
    (prismMap (M*w.val) w.val (lift z))| ≤ ε
  rw [map_lift, abs_of_nonneg (Stiffness.Slab.torusKernel_nonneg hj.symm hβ z)]
  exact hf z (outside hc)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass
end
