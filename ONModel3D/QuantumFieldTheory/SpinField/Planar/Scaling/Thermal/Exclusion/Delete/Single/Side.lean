module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! The observed side contains the whole crossing annulus and the
surviving wall. Every bond from that side to its complement meets
the rim facing the deleted wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open XY.Current (internalBonds mem_internal)
open Thermal.Ring (inner radius)
open Thermal.Ring.Lattice (band coupling state)
open Wall (Geometry)

variable {B K n : ℕ} {Λ : Finset Site} {p : Wall.Pair} {x : Site}

def side (Λ : Finset Site) (B K n : ℕ) (e : Bool) : Finset Site :=
  if e then Λ.filter fun x => inner B K * n / B ≤ ‖x‖ + 1
  else Λ ∩ box (B * n + 1)

theorem side_subset (Λ : Finset Site) (B K n : ℕ) (e : Bool) :
    side Λ B K n e ⊆ Λ := by
  cases e
  · exact Finset.inter_subset_left
  · exact Finset.filter_subset _ _

theorem contains (ha : annulus B K n ⊆ Λ) (e : Bool) :
    annulus B K n ⊆ side Λ B K n e := by
  intro x hx
  cases e
  · exact Finset.mem_inter.mpr ⟨ha hx,(Finset.mem_filter.mp hx).1⟩
  · exact Finset.mem_filter.mpr ⟨ha hx,(Finset.mem_filter.mp hx).2⟩

theorem annulus_nonempty (hg : Geometry p B K n) : (annulus B K n).Nonempty := by
  refine ⟨Pi.single 0 (n : ℤ), active_annulus hg true (sites_subset hg true
    (mem_sites.mpr ?_))⟩
  rw [Pi.norm_single]
  simp only [Int.norm_eq_abs, Int.cast_natCast, Nat.abs_cast, Wall.scale, ite_true, one_mul]
  constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) n]

theorem mem_annulus :
    x ∈ annulus B K n ↔ inner B K * n / B ≤ ‖x‖ + 1 ∧ ‖x‖ ≤ (B : ℝ) * n + 1 := by
  rw [annulus, Finset.mem_filter, Critical.mem_box_norm, Nat.cast_add, Nat.cast_one,
    Nat.cast_mul, and_comm]

theorem radii (hg : Geometry p B K n) :
    inner B K * n / B ≤ (B : ℝ) * n := by
  have hb : (1 : ℝ) ≤ B := by
    have := hg.collar
    exact_mod_cast (show 1 ≤ B by omega)
  exact (div_le_self (by linarith only [inner_steps hg]) hb).trans <|
    ((inner_small hg).trans (radius_lt hg)).le.trans <|
    le_mul_of_one_le_left (Nat.cast_nonneg _) hb

theorem step (f : LatticeBond) : ‖target f - f.1‖ = 1 := by
  rw [target, add_sub_cancel_left, Pi.norm_single, norm_one]

theorem layout (hg : Geometry p B K n) (ha : annulus B K n ⊆ Λ) (e : Bool) :
    Layout (annulus B K n) (side Λ B K n e) (gate B K n e) (gate B K n (!e)) := by
  refine ⟨contains ha e, gate_subset _ _ _ _, gate_subset _ _ _ _, gate_disjoint hg e, ?_⟩
  have aux (x y : Site) (hy : y ∈ side Λ B K n e) (hd : ‖x - y‖ = 1)
      (hx : x ∈ annulus B K n) (hn : y ∉ annulus B K n) : x ∈ gate B K n (!e) := by
    rw [mem_annulus] at hn
    cases e
    · refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      have hu := Critical.mem_box_norm.mp (Finset.mem_inter.mp hy).2
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hu
      have hl : ¬ inner B K * n / B ≤ ‖y‖ + 1 := fun h => hn ⟨h,hu⟩
      linarith only [hd, norm_sub_norm_le x y, not_le.mp hl]
    · refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      have hl : inner B K * n / B ≤ ‖y‖ + 1 := (Finset.mem_filter.mp hy).2
      have hu : ¬ ‖y‖ ≤ (B : ℝ) * n + 1 := fun h => hn ⟨hl,h⟩
      linarith only [hd, norm_sub_rev x y, norm_sub_norm_le y x, not_le.mp hu]
  intro f hf hn
  obtain ⟨hx,hy⟩ := mem_internal.mp hf
  rw [mem_internal] at hn
  exact ⟨fun hu => aux _ _ hy ((norm_sub_rev _ _).trans (step f)) hu (fun hv => hn ⟨hu,hv⟩),
    fun hv => aux _ _ hx (step f) hv (fun hu => hn ⟨hu,hv⟩)⟩

theorem front (hg : Geometry p B K n) (Λ : Finset Site) (e : Bool) :
    Front Λ (side Λ B K n e) (gate B K n e) := by
  have aux (x y : Site) (hy : y ∈ Λ) (hd : ‖x - y‖ = 1)
      (hx : x ∈ side Λ B K n e) (hn : y ∉ side Λ B K n e) : x ∈ gate B K n e := by
    have hr := radii hg
    cases e
    · have hu := Critical.mem_box_norm.mp (Finset.mem_inter.mp hx).2
      have hy' : y ∉ box (B * n + 1) := fun h => hn (Finset.mem_inter.mpr ⟨hy,h⟩)
      rw [Critical.mem_box_norm] at hy'
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hu hy'
      have hl : (B : ℝ) * n ≤ ‖x‖ + 1 := by
        linarith only [hd, norm_sub_rev x y, norm_sub_norm_le y x, not_le.mp hy']
      exact Finset.mem_filter.mpr ⟨mem_annulus.mpr ⟨hr.trans hl,hu⟩,hl⟩
    · have hl : inner B K * n / B ≤ ‖x‖ + 1 := (Finset.mem_filter.mp hx).2
      have hy' : ¬ inner B K * n / B ≤ ‖y‖ + 1 :=
        fun h => hn (Finset.mem_filter.mpr ⟨hy,h⟩)
      have hu : ‖x‖ ≤ inner B K * n / B + 1 := by
        linarith only [hd, norm_sub_norm_le x y, not_le.mp hy']
      exact Finset.mem_filter.mpr ⟨mem_annulus.mpr ⟨hl,hu.trans (by linarith only [hr])⟩,hu⟩
  intro f hf hn
  obtain ⟨hx,hy⟩ := mem_internal.mp hf
  exact ⟨fun hu => aux _ _ hy ((norm_sub_rev _ _).trans (step f)) hu (fun hv => hn ⟨hu,hv⟩),
    fun hv => aux _ _ hx (step f) hv (fun hu => hn ⟨hu,hv⟩)⟩

theorem band_annulus (hg : Geometry p B K n) : band K (radius B K n) ⊆ annulus B K n := by
  intro x hx
  have hb : (1 : ℝ) ≤ B := by
    have := hg.collar
    exact_mod_cast (show 1 ≤ B by omega)
  have hl := div_le_self (show 0 ≤ inner B K * n by linarith only [inner_steps hg]) hb
  have hu := Critical.mem_box_norm.mp (Ring.Lattice.band_subset _ _ hx)
  rw [Nat.cast_mul] at hu
  refine mem_annulus.mpr ⟨?_,?_⟩
  · linarith only [hl, inner_small hg, inner_steps hg, (Ring.Lattice.mem_band.mp hx).1]
  · linarith only [hu, hg.fits.outside, le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) n) hb,
      Nat.cast_nonneg (α := ℝ) n]

theorem near_bound (hg : Geometry p B K n) (hx : x ∈ neighborhood p.A) :
    ‖x‖ + 1 < inner B K * n / B := by
  rw [hg.near] at hx
  have hu := Critical.mem_box_norm.mp (Critical.Activation.neighborhood_box _ hx)
  rw [Wall.small, Nat.sub_add_cancel hg.steps] at hu
  have ht := Ring.inner_pos hg.collar hg.size
  have hf := Nat.floor_le (show 0 ≤ inner B K / (4 * B : ℝ) * n by positivity)
  have hs : (1 : ℝ) ≤ ⌊inner B K / (4 * B : ℝ) * n⌋₊ := by exact_mod_cast hg.steps
  have he : inner B K * n / B = 4 * (inner B K / (4 * B : ℝ) * n) := by ring
  linarith only [hu,hf,hs,he]

theorem annulus_region (hg : Geometry p B K n) : (annulus B K n : Set Site) ⊆ p.region := by
  intro x hx
  refine ⟨?_, fun hu => (near_bound hg (subset_neighborhood p.A hu)).not_ge
    (mem_annulus.mp hx).1⟩
  rw [hg.far]
  exact Critical.Cut.box_subset (Wall.large_bound hg.collar hg.fits) (Finset.mem_filter.mp hx).1

def remaining (p : Wall.Pair) (e : Bool) : Set Site :=
  if e then (p.D : Set Site)ᶜ else (neighborhood p.A : Set Site)

theorem remaining_subset (hg : Geometry p B K n) (e : Bool) (hx : x ∈ remaining p e)
    (hxΛ : x ∈ Λ) : x ∈ side Λ B K n e \ annulus B K n := by
  have hr := radii hg
  cases e
  · have hu := near_bound hg hx
    have hb : x ∈ box (B * n + 1) := by
      rw [Critical.mem_box_norm, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      linarith only [hu,hr]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxΛ,hb⟩,
      fun h => hu.not_ge (mem_annulus.mp h).1⟩
  · have hn : x ∉ box (B * n + 1) := by
      intro hm
      apply hx
      rw [hg.far]
      exact Critical.Cut.box_subset (Wall.large_bound hg.collar hg.fits) hm
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxΛ,?_⟩,
      fun h => hn (Finset.mem_filter.mp h).1⟩
    rw [Critical.mem_box_norm, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hn
    linarith only [hr, not_le.mp hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single
end
