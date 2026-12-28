module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Charged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Support
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! The two rounded activity windows, with one lattice layer of margin,
lie between the walls and outside the changed band. The wall functions
themselves also read only the two protected ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open Filter StatisticalMechanics
open Thermal.Ring (inner radius Fits)

variable {B K n : ℕ} {p : Pair} {x : Site}

def small (B K n : ℕ) : ℕ := ⌊inner B K / (4 * B : ℝ) * n⌋₊ - 1
def large (B n : ℕ) : ℕ := 4 * B * n - 1

def active (B K n : ℕ) (e : Bool) : Finset Site :=
  (box (B * n + 1)).filter fun x =>
    scale B K e * n / B ≤ ‖x‖ + 1 ∧ ‖x‖ ≤ B * scale B K e * n + 1

theorem active_subset (B K n : ℕ) (e : Bool) :
    (active B K n e : Set Site) ⊆ Delete.collarSites B K n := by
  intro x hx
  have h := (Finset.mem_filter.mp hx).2
  cases e
  · exact Or.inl h.2
  · exact Or.inr (by simpa [scale] using h.1)

/-- Rounding a small wall of fixed positive physical radius eventually
leaves a nonempty strict interior. -/
theorem eventually_steps (hB : 8 < B) (hK : 256 ≤ K) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊inner B K / (4 * B : ℝ) * n⌋₊ := by
  have hi := Ring.inner_pos hB hK
  exact (tendsto_nat_floor_mul_atTop _ (by positivity :
    0 < inner B K / (4 * B : ℝ))).eventually (eventually_ge_atTop 1)

/-- The radii select the exterior layers of strict lattice interiors. -/
structure Geometry (p : Pair) (B K n : ℕ) : Prop where
  collar : 8 < B
  size : 256 ≤ K
  fits : Fits B K n
  steps : 1 ≤ ⌊inner B K / (4 * B : ℝ) * n⌋₊
  near : p.A = box (small B K n)
  far : p.D = box (large B n)

private theorem inner_le (hK : 256 ≤ K) (hn : Fits B K n) :
    inner B K * n ≤ (n : ℝ) := by
  have h := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (radius B K n))
    (show (1 : ℝ) ≤ K by exact_mod_cast (by omega : 1 ≤ K))
  linarith only [hn.inside, h, hn.outside, Nat.cast_nonneg (α := ℝ) n]

theorem mem_active (hK : 256 ≤ K) (hn : Fits B K n) (e : Bool) :
    x ∈ active B K n e ↔
      scale B K e * n / B ≤ ‖x‖ + 1 ∧ ‖x‖ ≤ B * scale B K e * n + 1 := by
  rw [active, Finset.mem_filter, Critical.mem_box_norm]
  refine ⟨And.right, fun h => ⟨h.2.trans ?_, h⟩⟩
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, mul_assoc]
  apply add_le_add_left _ _
  exact mul_le_mul_of_nonneg_left (by cases e; exact inner_le hK hn; simp [scale])
    (Nat.cast_nonneg _)

theorem large_bound (hB : 8 < B) (hn : Fits B K n) : B * n + 1 ≤ large B n := by
  have h := hn.outer_steps
  have h1 : 0 < B * n := Nat.mul_pos (by omega) (by omega)
  unfold large
  rw [mul_assoc]
  omega

theorem near_box (hB : 8 < B) (hK : 256 ≤ K) (hn : Fits B K n)
    (hs : 1 ≤ ⌊inner B K / (4 * B : ℝ) * n⌋₊) :
    neighborhood (box (small B K n)) ⊆ box (radius B K n) := by
  have ht := Ring.inner_pos hB hK
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  refine (Critical.Activation.neighborhood_box _).trans (Critical.Cut.box_subset ?_)
  rw [small, Nat.sub_add_cancel hs]
  apply Nat.cast_le (α := ℝ) |>.mp
  refine (Nat.floor_le (by positivity : 0 ≤ inner B K / (4 * B : ℝ) * n)).trans ?_
  have h := div_le_self ht.le (by linarith : (1 : ℝ) ≤ 4 * B)
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n), hn.inside,
    mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) n)]

theorem nested (hB : 8 < B) (hK : 256 ≤ K) (hn : Fits B K n)
    (hs : 1 ≤ ⌊inner B K / (4 * B : ℝ) * n⌋₊) :
    neighborhood (box (small B K n)) ⊆ box (large B n) := by
  have h := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (radius B K n))
    (show (1 : ℝ) ≤ K by exact_mod_cast (by omega : 1 ≤ K))
  have hr : radius B K n ≤ n := by
    exact_mod_cast (show (radius B K n : ℝ) ≤ n by linarith only [h, hn.outside, h.trans hn.outside.le])
  have hb : n ≤ B * n := Nat.le_mul_of_pos_left _ (by omega)
  exact (near_box hB hK hn hs).trans (Critical.Cut.box_subset
    ((hr.trans hb).trans ((Nat.le_succ _).trans (large_bound hB hn))))

namespace Geometry

theorem region (h : Geometry p B K n) (e : Bool) :
    (active B K n e : Set Site) ⊆ p.region := by
  intro x hx
  obtain ⟨hx', hx''⟩ := Finset.mem_filter.mp hx
  rw [Pair.region, h.near, h.far]
  refine ⟨Critical.Cut.box_subset (large_bound h.collar h.fits) hx', fun hin => ?_⟩
  have hb := h.collar
  have hB : 0 < (B : ℝ) := by positivity
  have ht := Ring.inner_pos hb h.size
  have hf := Nat.floor_le (by positivity : 0 ≤ inner B K / (4 * B : ℝ) * n)
  have hs : 1 ≤ inner B K / (4 * B : ℝ) * n :=
    (show (1 : ℝ) ≤ ⌊inner B K / (4 * B : ℝ) * n⌋₊ by exact_mod_cast h.steps).trans hf
  have hsmall := Critical.mem_box_norm.mp hin
  rw [small, Nat.cast_sub h.steps, Nat.cast_one] at hsmall
  have hl : inner B K * n / B ≤ ‖x‖ + 1 := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hB.le) hx''.1
    cases e
    · exact le_rfl
    · simpa [scale] using inner_le h.size h.fits
  have he : inner B K * n / B = 4 * (inner B K / (4 * B : ℝ) * n) := by ring
  linarith only [hf, hs, hsmall, hl, he]

theorem depends (h : Geometry p B K n) {Ω : Type*} {d : ℝ} {E : Bool → Set Ω}
    {M : Bool × Bool → Set Ω} (e : Bool) :
    DependsOn ((p.trial B K d E M).wall e) (Delete.ends K (radius B K n)) := by
  refine (p.depends e).mono fun x hx => ?_
  obtain ⟨hx, ho⟩ := Finset.mem_sdiff.mp hx
  cases e
  · left
    rw [h.near] at hx
    exact Critical.mem_box_norm.mp (near_box h.collar h.size h.fits h.steps hx)
  · right
    rw [h.far] at ho
    have hB : n ≤ B * n := Nat.le_mul_of_pos_left _ (by have := h.collar; omega)
    have hl : (n : ℝ) ≤ large B n :=
      by exact_mod_cast hB.trans ((Nat.le_succ _).trans (large_bound h.collar h.fits))
    linarith only [h.fits.outside, hl, not_le.mp (mt Critical.mem_box_norm.mpr ho)]

end Geometry
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
