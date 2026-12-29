module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Outside.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Outside.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Volume
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! For a fixed lattice row, bounded finite-volume predictions outside
the hole give a finite exterior reading of the infinite-volume state. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Outside

open Filter Finset MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Plane (Bit block block_mono data layer mem_block sample)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Wave (restrictBits rest)
open scoped BigOperators

/-- A finite exterior reading attains the accuracy of the volume and
digit predictions, up to the stated tolerance. -/
theorem exists_reading {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (i : ℕ) (Y : Finset Sweep.Site) (r : Reading)
    {δ ε : ℝ} (hε : 0 < ε)
    (h : ∀ n₀ : ℕ, ∃ n ≥ n₀, ∀ k₀ : ℕ, ∃ k ≥ k₀,
      ∃ g : UniqueCFT.Entropy.Pattern (Patch.total (i,n,k) \ block k Y) → ℝ,
        (∀ p, |g p| ≤ 1) ∧
        (∑ p : UniqueCFT.Entropy.Pattern (Patch.total (i,n,k)),
          UniqueCFT.Entropy.weight (data (sample n)) p *
            (r.wave (i,n,k) p - g (rest (block k Y) p)) ^ 2) ≤ δ) :
    ∃ t : Reading, (∀ b ∈ t.s, b.1 ∉ Y) ∧ ‖r.lattice ν - t.lattice ν‖ ^ 2 ≤ δ + ε := by
  have hε₀ : 0 < ε / 32 := div_pos hε (by norm_num)
  have em := Remote.eventually_cmi hν Y (sq_pos_of_pos hε₀)
  obtain ⟨m, ⟨hY, en⟩, hsites⟩ :=
    (em.and (Scaling.Equator.Plane.Limit.eventually_layer (r.s.image Prod.fst))).exists
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (en.and (Volume.eventually_digits hν (layer m) (half_pos hε)))
  obtain ⟨n, hn, hnrow⟩ := h n₀
  obtain ⟨⟨hmn, ek⟩, hvol⟩ := hn₀ n hn
  have er : ∀ᶠ k : ℕ in atTop, r.s ⊆ block k (layer m) := by
    refine (eventually_all_finset r.s).mpr fun b hb => ?_
    filter_upwards [eventually_gt_atTop b.2] with k hk
    exact mem_block.mpr ⟨hsites (mem_image_of_mem _ hb), hk⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (ek.and er)
  obtain ⟨k, hk, g, hg, hδ⟩ := hnrow k₀
  obtain ⟨hcmi, hr⟩ := hk₀ k hk
  have hrn : r.s ⊆ Patch.total (i,n,k) := hr.trans (block_mono le_rfl hmn)
  let f : UniqueCFT.Entropy.Pattern (block k (layer m)) → ℝ := fun p => r.f (restrictBits hr p)
  simp only [Reading.wave, dite_eq_left hrn] at hδ
  obtain ⟨g₀, hg₀, hlocal⟩ :=
    window (data (sample n)) hY hmn f (fun p => r.le_one _) g hg (by exact hδ)
  have hscreen := Real.sqrt_le_sqrt hcmi
  rw [Real.sqrt_sq hε₀.le] at hscreen
  have ht : block k (layer m \ Y) ⊆ block k (layer m) := block_mono le_rfl sdiff_subset
  let t : Reading := ⟨block k (layer m \ Y), g₀, hg₀⟩
  let loss := digitLoss hr ht r.f g₀
  have hcompare := (abs_le.mp (hvol k loss (digitLoss_le_four hr ht r.le_one hg₀))).1
  have hfinite :
      (∑ p : UniqueCFT.Entropy.Pattern (block k (layer m)),
        UniqueCFT.Entropy.weight (data (sample n)) p * loss p) ≤ δ + ε / 2 := by
    refine hlocal.trans ?_
    linarith only [hscreen]
  refine ⟨t, fun b hb => (mem_sdiff.mp (mem_block.mp hb).1).2, ?_⟩
  rw [Reading.norm_sub_lattice_sq]
  change (∫ σ, (r.f (UniqueCFT.Entropy.readPattern r.s (Scaling.Equator.Plane.word σ)) -
    g₀ (UniqueCFT.Entropy.readPattern t.s (Scaling.Equator.Plane.word σ))) ^ 2 ∂ν.toMeasure) ≤ δ + ε
  rw [← sum_digitLoss ν hr ht r.f g₀]
  change (∑ p : UniqueCFT.Entropy.Pattern (block k (layer m)),
    UniqueCFT.Entropy.weight (data ν) p * loss p) ≤ δ + ε
  linarith only [hfinite, hcompare]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Outside
end
