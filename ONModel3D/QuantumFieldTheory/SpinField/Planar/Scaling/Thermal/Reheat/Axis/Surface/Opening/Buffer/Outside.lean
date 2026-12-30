module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Outside.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Outside.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Area.Digit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Volume
import ONModel3D.StatisticalMechanics.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A remote digit record can be discarded before passing to the
infinite-volume plane. The comparison is uniform in digit depth on a
fixed window and at one fixed temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open StatisticalMechanics Finset
open Equator.Plane (Bit block block_mono data layer mem_block place word measurable_word digit)
open Equator.Loop.Time.Light
open UniqueCFT.Entropy (readPattern)
open Recovery.Plane.Hole.Volume (sum_data_eq_integral)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Hole.Outside
open Equator.Prior.Square (shannon)
open Wave (restrictBits rest)
open scoped Topology

theorem eventually_digits (β : Band) (M : Finset UniqueCFT.Entropy.Sweep.Site)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (f : UniqueCFT.Entropy.Pattern (block k M) → ℝ),
      (∀ p, |f p| ≤ 4) →
      |(∑ p, UniqueCFT.Entropy.weight (data (sample β n)) p * f p) - (∑ p, UniqueCFT.Entropy.weight (data (XY.freeState β)) p * f p)| ≤ ε := by
  let W := M.image place
  have hs : Tendsto (sample β) atTop (𝓝 (XY.freeState β)) :=
    XY.tendsto_freeLaw (Surface.Plane.positive β).le eventually_subset_box
  have h := eventually_forall_volume_window (N := 2) (Ω := box)
    (a := fun _ : ℕ => β.val) (b := fun _ => 0) (σ := fun _ => XY.aligned)
    tendsto_const_nhds eventually_subset_box hs W 4 hε
  filter_upwards [h] with n hn k f hf
  let F (η : Pattern 2 W) := f (readPattern (block k M) (word (fillRegion W XY.aligned η)))
  have hr : Measurable (readPattern (block k M)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hm : Measurable F :=
    (measurable_of_countable f).comp (hr.comp (measurable_word.comp (continuous_fill W _).measurable))
  have he (σ : SpinConfiguration 2) :
      F (fun i => σ i.val) = f (readPattern (block k M) (word σ)) := by
    apply congrArg f
    funext i
    have hi : place i.val.1 ∈ W :=
      Finset.mem_image_of_mem _ (Finset.mem_product.mp i.property).1
    change digit i.val.2 (fillRegion W XY.aligned (fun j => σ j.val) (place i.val.1)) =
      digit i.val.2 (σ (place i.val.1))
    rw [fillRegion, dite_eq_left hi]
  have ht := hn F hm fun η => by simpa only [Real.norm_eq_abs] using hf _
  rw [sum_data_eq_integral, sum_data_eq_integral]
  simpa only [he, Real.norm_eq_abs, sample, XY.freeLaw] using ht.le

open UniqueCFT.Entropy

/-- Once the retained square is large, the remaining record costs at
most the prescribed amount for all sufficiently fine inner meshes. -/
def Tail (β : Band) (Y : Finset Sweep.Site) (ε : ℝ) : Prop :=
  ∀ᶠ m in atTop, Y ⊆ layer m ∧ ∀ᶠ n in atTop, layer m ⊆ layer n ∧ ∀ᶠ k in atTop,
    cmi (shannon (data (sample β n))) (block k Y) (block k (layer m \ Y))
      (block k (layer n \ layer m)) ≤ ε

theorem outside (β : Band) (i : ℕ) (Y : Finset Sweep.Site) (r : Reading)
    {δ ε : ℝ} (hε : 0 < ε) (em : Tail β Y ((ε / 32) ^ 2))
    (h : ∀ n₀ : ℕ, ∃ n ≥ n₀, ∀ k₀ : ℕ, ∃ k ≥ k₀, Predict β r Y (i,n,k) δ) :
    ∃ t : Reading, (∀ b ∈ t.s, b.1 ∉ Y) ∧
      ‖r.lattice (XY.freeState β) - t.lattice (XY.freeState β)‖ ^ 2 ≤ δ + ε := by
  unfold Tail at em
  have hε₀ : 0 < ε / 32 := div_pos hε (by norm_num)
  obtain ⟨m, ⟨hY, en⟩, hsites⟩ :=
    (em.and (Scaling.Equator.Plane.Limit.eventually_layer (r.s.image Prod.fst))).exists
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (en.and (eventually_digits β (layer m) (half_pos hε)))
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
    window (data (sample β n)) hY hmn f (fun p => r.le_one _) g hg (by exact hδ)
  have hscreen := Real.sqrt_le_sqrt hcmi
  rw [Real.sqrt_sq hε₀.le] at hscreen
  have ht : block k (layer m \ Y) ⊆ block k (layer m) := block_mono le_rfl sdiff_subset
  let t : Reading := ⟨block k (layer m \ Y), g₀, hg₀⟩
  let loss := digitLoss hr ht r.f g₀
  have hcompare := (abs_le.mp (hvol k loss (digitLoss_le_four hr ht r.le_one hg₀))).1
  have hfinite :
      (∑ p : UniqueCFT.Entropy.Pattern (block k (layer m)),
        UniqueCFT.Entropy.weight (data (sample β n)) p * loss p) ≤ δ + ε / 2 := by
    refine hlocal.trans ?_
    linarith only [hscreen]
  refine ⟨t, fun b hb => (mem_sdiff.mp (mem_block.mp hb).1).2, ?_⟩
  rw [Reading.norm_sub_lattice_sq]
  change (∫ σ, (r.f (UniqueCFT.Entropy.readPattern r.s (Scaling.Equator.Plane.word σ)) -
    g₀ (UniqueCFT.Entropy.readPattern t.s (Scaling.Equator.Plane.word σ))) ^ 2 ∂(XY.freeState β).toMeasure) ≤ δ + ε
  rw [← sum_digitLoss (XY.freeState β) hr ht r.f g₀]
  change (∑ p : UniqueCFT.Entropy.Pattern (block k (layer m)),
    UniqueCFT.Entropy.weight (data (XY.freeState β)) p * loss p) ≤ δ + ε
  linarith only [hfinite, hcompare]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer
end
