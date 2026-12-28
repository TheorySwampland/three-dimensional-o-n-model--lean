module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Cut.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Cut

/-! Location of both layers carrying a single cut. The cost of
pinning one layer against its surviving side is bounded by the response
of one fixed-ratio annulus at the critical coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open XY.Current (internalBonds mem_internal)
open Thermal.Ring (inner radius)
open Thermal.Ring.Lattice (band coupling state)
open Wall (Geometry)

open Stress.Fixed.Construction.Visible.Cut (boundary)
open Stress.Fixed.Construction.WallGate.Angle (UniformCross)
open Critical.Cut (crossing mem_crossing)
open Current (standardCurvature)

variable {B K n : ℕ} {p : Wall.Pair} {C : ℝ}

/-- The Boolean denotes the surviving end. -/
def depth (B K n : ℕ) (e : Bool) : ℕ :=
  if e then ⌊inner B K / (8 * B : ℝ) * n⌋₊ else 16 * B * n

def Ready (B K n : ℕ) : Prop := 2 ≤ depth B K n true

theorem eventually_ready (hB : 8 < B) (hK : 256 ≤ K) :
    ∀ᶠ n : ℕ in atTop, Ready B K n := by
  have hi := Ring.inner_pos hB hK
  exact (tendsto_nat_floor_mul_atTop _ (by positivity :
    0 < inner B K / (8 * B : ℝ))).eventually (eventually_ge_atTop 2)

theorem large_product (hg : Geometry p B K n) : 2 ≤ B * n :=
  hg.fits.outer_steps.trans (Nat.le_mul_of_pos_left _ (by have := hg.collar; omega))

theorem depth_pos (hg : Geometry p B K n) (hr : Ready B K n) (e : Bool) :
    1 ≤ depth B K n e := by
  cases e
  · change 1 ≤ 16 * B * n
    rw [mul_assoc]
    have := large_product hg
    omega
  · exact le_trans (by decide : 1 ≤ 2) hr

def bonds (B K n : ℕ) (e : Bool) := crossing (box (depth B K n e))

theorem bonds_ends (hg : Geometry p B K n) (hr : Ready B K n) (e : Bool) :
    bonds B K n e ⊆ internalBonds (boundary (depth B K n e)) := by
  intro f hf
  apply mem_internal.mpr
  apply Stress.Fixed.Construction.Visible.Cut.ends (depth_pos hg hr e)
    (D := bonds B K n e) f
  refine Finset.mem_sdiff.mpr ⟨hf, fun hn => ?_⟩
  have he := (Stress.Fixed.Construction.Visible.Cut.mem_edges.mp hn).2
  rcases mem_crossing.mp hf with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact hy (he.mp hx)
  · exact hx (he.mpr hy)

theorem inner_boundary (hg : Geometry p B K n) (hr : Ready B K n) :
    boundary (depth B K n true) ⊆ p.A := by
  rw [hg.near]
  refine Finset.sdiff_subset.trans (Critical.Cut.box_subset ?_)
  have ht := Ring.inner_pos hg.collar hg.size
  have hl : 2 * depth B K n true ≤ ⌊inner B K / (4 * B : ℝ) * n⌋₊ := by
    apply (Nat.le_floor_iff (by positivity : 0 ≤ inner B K / (4 * B : ℝ) * n)).mpr
    rw [Nat.cast_mul, Nat.cast_ofNat]
    change 2 * (⌊inner B K / (8 * B : ℝ) * n⌋₊ : ℝ) ≤ _
    refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    exact le_of_eq (by ring)
  unfold Wall.small
  unfold Ready at hr
  omega

theorem outer_boundary (hg : Geometry p B K n) :
    (boundary (depth B K n false) : Set Site) ⊆ (p.D : Set Site)ᶜ := by
  intro x hx hd
  rw [hg.far] at hd
  apply (Finset.mem_sdiff.mp hx).2
  refine Critical.Cut.box_subset ?_ hd
  change 4 * B * n - 1 ≤ 16 * B * n - 1
  rw [mul_assoc, mul_assoc]
  omega

private theorem inside (hg : Geometry p B K n) (hr : Ready B K n) (Λ : Finset Site) :
    ∀ x ∈ side Λ B K n true, x ∉ box (4 * (depth B K n true + 1)) := by
  intro x hx hb
  have hl : inner B K * n / B ≤ ‖x‖ + 1 := (Finset.mem_filter.mp hx).2
  have hu := Critical.mem_box_norm.mp hb
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hu
  have ht := Ring.inner_pos hg.collar hg.size
  have hf : (depth B K n true : ℝ) ≤ inner B K / (8 * B : ℝ) * n :=
    Nat.floor_le (by positivity)
  have he : inner B K * n / B = 8 * (inner B K / (8 * B : ℝ) * n) := by ring
  have hm : (2 : ℝ) ≤ depth B K n true := by exact_mod_cast (show 2 ≤ depth B K n true from hr)
  linarith only [hl,hu,hf,he,hm]

private theorem outside (hg : Geometry p B K n) :
    ∀ x ∈ boundary (depth B K n false), x ∉ box (4 * (B * n + 1)) := by
  intro x hx hb
  refine (Finset.mem_sdiff.mp hx).2 (Critical.Cut.box_subset ?_ hb)
  change 4 * (B * n + 1) ≤ 16 * B * n - 1
  rw [mul_assoc 16]
  have := large_product hg
  omega

theorem separated (hg : Geometry p B K n) (hr : Ready B K n) (Λ : Finset Site) (e : Bool) :
    Disjoint (side Λ B K n e) (boundary (depth B K n e)) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  cases e
  · exact outside hg x hy (Critical.Cut.box_subset (by omega : B * n + 1 ≤ 4 * (B * n + 1))
      (Finset.mem_inter.mp hx).2)
  · exact inside hg hr Λ x hx (Critical.Cut.box_subset (by omega :
      depth B K n true + 1 ≤ 4 * (depth B K n true + 1)) (Finset.mem_sdiff.mp hy).1)

theorem response (hg : Geometry p B K n) (hr : Ready B K n)
    (hc : ∀ r : ℕ, 1 ≤ r → standardCurvature r ≤ C) (Λ : Finset Site) (e : Bool) :
    UniformCross Λ (side Λ B K n e) (boundary (depth B K n e)) (6 * C) := by
  cases e
  · have hm := large_product hg
    have hu := Current.Twist.annulus (B * n + 1) (by omega) 0 Λ (side Λ B K n false)
      (boundary (depth B K n false))
      (fun x hx => by rw [sub_zero]; exact (Finset.mem_inter.mp hx).2)
      (fun x hx => by rw [sub_zero]; exact outside hg x hx)
    exact fun t ht => (hu t ht).trans (mul_le_mul_of_nonneg_left (hc _ (by omega)) (by norm_num))
  · have hm := depth_pos hg hr true
    have hu := Stress.Fixed.Construction.WallGate.Angle.uniformCross_swap <|
      Current.Twist.annulus (depth B K n true + 1) (by omega) 0 Λ
        (boundary (depth B K n true)) (side Λ B K n true)
        (fun x hx => by rw [sub_zero]; exact (Finset.mem_sdiff.mp hx).1)
        (fun x hx => by rw [sub_zero]; exact inside hg hr Λ x hx)
    exact fun t ht => (hu t ht).trans (mul_le_mul_of_nonneg_left (hc _ (by omega)) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single
end
