module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Enclosure

/-! The half-open terminal window is a union of whole parent cells at every selected exponent. No endpoint is lost at negative coordinates or at the two boundary planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local

open Filter MeasureTheory Budget Bridge Threshold Crossing
open Bridge.Prediction (region mem_region region_mono observedSites mem_observedSites)
open Relative (points block block_dist)
open Relative.Probe (points_in points_card lifted_points frame frame_inside frame_outside)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Λ : Finset Site} {s : Segment} {x y z : Site} {n i j N L D : ℕ}
    {a b w : ↥Λ} {q : ↥Λ → ℝ} {T Y : Finset ↥Λ}
    {K A η δ ρ : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ

def corner (n : ℕ) (x : Site) : Site := fun i => tile n x i * (2:ℤ)^n

theorem mem_block : y ∈ block (corner n x) n ↔ tile n y = tile n x := by
  simp only [block,Encounter.mem_cube,corner,tile_iff,Nat.cast_pow,Nat.cast_ofNat]

theorem block_self (n : ℕ) (x : Site) : x ∈ block (corner n x) n := mem_block.mpr rfl

theorem tile_near (h : tile n y = tile n x) : dist y x < (2:ℝ)^n :=
  block_dist (block_self n x) (mem_block.mpr h)

theorem block_in (x : Site) (n : ℕ) : block (corner n x) n ⊆ region x (2^n) := by
  intro y hy
  rw [mem_region,Critical.mem_box_norm,← dist_eq_norm,Nat.cast_pow,Nat.cast_two]
  exact (tile_near (mem_block.mp hy)).le

private theorem interval {c r t u v : ℤ} (hr : 0 < r)
    (hu : t*r ≤ u ∧ u < t*r+r) (hv : t*r ≤ v ∧ v < t*r+r)
    (hx : -(c*r) ≤ u ∧ u < c*r) : -(c*r) ≤ v ∧ v < c*r := by
  have h₁ : -c ≤ t := by
    by_contra! h
    have hl := mul_le_mul_of_nonneg_right (show t+1 ≤ -c by omega) hr.le
    rw [add_mul,one_mul,neg_mul] at hl
    omega
  have h₂ : t < c := by
    by_contra! h
    exact hx.2.not_ge ((mul_le_mul_of_nonneg_right h hr.le).trans hu.1)
  have ha := mul_le_mul_of_nonneg_right h₁ hr.le
  have hb := mul_le_mul_of_nonneg_right (show t+1 ≤ c by omega) hr.le
  rw [neg_mul] at ha
  rw [add_mul,one_mul] at hb
  omega

theorem same_window (hn : n ≤ N) (hx : Window L (2^N) x) (hy : tile n y = tile n x) :
    Window L (2^N) y := by
  have h₁ := tile_iff.mp (show tile N x = tile N x from rfl)
  have h₂ := tile_iff.mp (tile_mono hn hy)
  have hp : 0 < (2:ℤ)^N := by positivity
  constructor
  · simpa only [one_mul,Nat.cast_pow,Nat.cast_two] using
      interval (c := 1) hp (h₁ 0) (h₂ 0) (by simpa using hx.1)
  intro i
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_two] using
    interval (c := (↑(L+1:ℕ):ℤ)) hp (h₁ i) (h₂ i) (by simpa using hx.2 i)

theorem cell_points (hb : b ∈ ends Λ L (2^N)) (hs : s.v ≤ N)
    (hv : region b.val (2^s.v) ⊆ Λ) :
    points (Experiment.cell Subtype.val s (ends Λ L (2^N)) b) =
      block (corner s.v b.val) s.v := by
  have he : Experiment.cell Subtype.val s (ends Λ L (2^N)) b =
      observedSites Λ (block (corner s.v b.val) s.v) := by
    ext j
    rw [Experiment.cell,Finset.mem_filter,mem_observedSites,mem_block]
    exact ⟨And.right,fun h => ⟨mem_ends.mpr (same_window hs (mem_ends.mp hb) h),h⟩⟩
  rw [he,lifted_points ((block_in _ _).trans hv)]

theorem cell_card (h : points T = block (corner i x) i) : T.card = (2^i)^3 := by
  rw [← points_card,h,block,Encounter.cube_card]

theorem same_tile (h : points T = block (corner i x) i) (hw : w ∈ T) :
    tile i w.val = tile i x :=
  mem_block.mp (h ▸ (points_in T).mpr hw)

theorem tile_card {t : ℕ} (h : ∀ u ∈ T, tile t u.val = tile t x) : T.card ≤ (2^t)^3 := by
  have hs : points T ⊆ block (corner t x) t := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    exact mem_block.mpr (h u hu)
  rw [← points_card,← Encounter.cube_card (corner t x)]
  exact Finset.card_le_card hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local
end
