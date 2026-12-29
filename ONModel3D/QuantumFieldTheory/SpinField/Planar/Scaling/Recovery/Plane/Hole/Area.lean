module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Area.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Separate.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Patch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A hole of bounded rescaled diameter and its exterior have uniformly
bounded conditional information after reading the buffer angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Area

open Filter Finset UniqueCFT.Entropy
open scoped Topology
open Scaling.Equator
open Scaling.Equator.Loop.Time
open Plane (block data layer place sample)
open Prior (flat)
open Prior.Square (shannon)

private theorem planar_norm (x y : Sweep.Site) :
    ‖place x - place y‖ ≤ |(y 0 : ℝ) - x 0| + |(y 1 : ℝ) - x 1| := by
  have h₀ := abs_nonneg ((y 0 : ℝ) - x 0)
  have h₁ := abs_nonneg ((y 1 : ℝ) - x 1)
  refine (pi_norm_le_iff_of_nonneg (add_nonneg h₀ h₁)).mpr fun i => ?_
  rw [Pi.sub_apply, Int.norm_eq_abs, Int.cast_sub]
  fin_cases i
  · change |((0 : ℤ) : ℝ) - (0 : ℤ)| ≤ _
    simpa only [Int.cast_zero, sub_zero, abs_zero] using add_nonneg h₀ h₁
  · change |(x 0 : ℝ) - y 0| ≤ _
    rw [abs_sub_comm (x 0 : ℝ)]
    exact le_add_of_nonneg_right h₁
  · change |(x 1 : ℝ) - y 1| ≤ _
    rw [abs_sub_comm (x 1 : ℝ)]
    exact le_add_of_nonneg_left h₀

theorem bounded (U : Filter ℕ) (Y Z : Light.Patch) (r : ℕ → ℝ)
    {K s : ℝ} (hs : 0 < s) (hr : Tendsto r U atTop)
    (hgeom : ∀ᶠ i in U, ∀ᶠ n : ℕ in atTop,
      Y i n ⊆ layer n ∧ Z i n ⊆ layer n ∧ Disjoint (Y i n) (Z i n) ∧
      (∀ y ∈ Y i n, ‖place y‖ ≤ K * r i) ∧
      (∀ y ∈ Y i n, ∀ x ∈ layer n \ (Y i n ∪ Z i n), s * r i ≤ ‖place y - place x‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in Light.mesh U,
      UniqueCFT.Entropy.cmi (shannon (data (sample p.2.1))) (Y.bits p) (Z.bits p)
        (Light.Patch.total p \ (Y.bits p ∪ Z.bits p)) ≤ C := by
  obtain ⟨c,hc,hBlock⟩ := Prior.Sheet.bound 2 1
  let k : ℕ := ⌈32*K/s⌉₊
  let l (i : ℕ) : ℝ := s * r i / 32
  let C₀ : ℝ := ((Rim.Separate.columns k).card : ℝ) * c
  have hC₀ : 0 ≤ C₀ := mul_nonneg (Nat.cast_nonneg _) hc
  refine ⟨C₀ + 1, add_nonneg hC₀ zero_le_one, ?_⟩
  rw [Light.eventually_mesh]
  filter_upwards [hr.eventually_ge_atTop (32/s), hgeom] with i hri hi
  have hℓ : 1 ≤ l i := by
    have h := (div_le_iff₀ hs).mp hri
    unfold l
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 32), one_mul, mul_comm]
    exact h
  have hrad : K * r i ≤ (k:ℝ) * l i := by
    calc
      _ = (32*K/s) * l i := by
        unfold l
        field_simp [hs.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (zero_le_one.trans hℓ)
  have hPad : ∀ᶠ n : ℕ in atTop, K * r i + 16*l i ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hi, hPad] with n hn hpad
  obtain ⟨hy,hz,hYZ,hnear,hfar⟩ := hn
  let B := layer n \ (Y i n ∪ Z i n)
  have hb : B ⊆ layer n := sdiff_subset
  have hbZ : Disjoint B (Z i n) :=
    disjoint_left.mpr fun x hx hxZ => (mem_sdiff.mp hx).2 (mem_union_right _ hxZ)
  have hRoom : Rim.Separate.Room n k (l i) 0 (flat (Y i n)) := by
    intro x hx
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hx
    constructor
    · linarith only [hnear y hy', hpad]
    · rw [sub_zero]
      exact (hnear y hy').trans hrad
  have hSep (x : Sweep.Site) (hx : x ∈ B) (y : Sweep.Site) (hy' : y ∈ Y i n) :
      32*l i ≤ |(x 0 : ℝ) - y 0| + |(x 1 : ℝ) - y 1| := by
    calc
      _ = s * r i := by unfold l; ring
      _ ≤ ‖place y - place x‖ := hfar y hy' x hx
      _ ≤ _ := planar_norm y x
  have hbound : Prior.cmi (sample n) (flat (Z i n)) (flat (Y i n)) (flat B) ≤ C₀ :=
    Rim.Separate.planar (a := 0) rfl (hBlock n) hc hℓ hz hy hb hYZ hbZ hRoom hSep
  have hlim := digits_limit hy hz hYZ
  exact hlim.eventually_le_const (hbound.trans_lt (lt_add_of_pos_right _ zero_lt_one))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Area
end
