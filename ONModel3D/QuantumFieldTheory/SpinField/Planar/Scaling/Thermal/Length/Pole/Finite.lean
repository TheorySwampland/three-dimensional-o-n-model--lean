module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Identify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Volume
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Identity

/-! The two finite-strength stars are dominated by hard wiring. An
upper bound along arbitrarily large boxes therefore controls the same
ratio at every finite strength in the full free state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole

open Filter StatisticalMechanics PhaseDiagram NonGaussian.Bridge
open Ring.Lattice.Certificate

variable {s N : ℕ} {c : Site} {β t z : ℝ}

def block (s N : ℕ) (c : Site) : Finset ↥(box N) :=
  Finset.univ.filter fun x => x.val ∈ cube s c

theorem mem_block {x : ↥(box N)} : x ∈ block s N c ↔ x.val ∈ cube s c := by
  simp [block]

theorem block_image (h : cube s c ⊆ box N) :
    (block s N c).image Subtype.val = cube s c := by
  ext x
  refine ⟨fun hx => ?_, fun hx => Finset.mem_image.mpr ⟨⟨x,h hx⟩, mem_block.mpr hx, rfl⟩⟩
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact mem_block.mp hy

theorem block_zero (s N : ℕ) : block s N 0 = Weak.left s N := by
  ext
  rw [mem_block, cube_zero, Weak.mem_left]

theorem block_center (s N : ℕ) : block s N (center s) = Weak.right s N := by
  ext
  rw [mem_block, mem_cube, Weak.mem_right, Critical.mem_box_norm]

theorem ratio_le_tau {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) {A B : Finset V} {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hd : Disjoint A B) (ht : 0 ≤ t) :
    Ring.Patch.ratio g A B a b t ≤ Ring.Patch.τ g A B := by
  refine ge_of_tendsto (Ring.Patch.tendsto_star g A B a b ha hb hd) ?_
  filter_upwards [eventually_ge_atTop t] with r hr
  rw [Ring.Patch.ratio_eq g A B a b ht, Ring.Patch.ratio_eq g A B a b (ht.trans hr)]
  exact FixedCenter.Four.Word.fourier_mono _ (Ring.Patch.starGraph g A B a b ht).nonneg
    (B := (Ring.Patch.starGraph g A B a b (ht.trans hr)).coupling)
    (fun e => by cases e with | inl => exact le_rfl | inr => exact hr) _

theorem axial_le (hβ : 0 ≤ β) (hs : 1 ≤ s) (ht : 0 ≤ t)
    (hz : ∃ᶠ N in atTop, twoEnds hβ s N ≤ z) :
    ratio (XY.freeState β) (cube s 0) (cube s (center s)) 0 (center s) t ≤ z := by
  have hlim : Tendsto box atTop atTop := tendsto_atTop.mpr eventually_subset_box
  apply le_of_tendsto_of_frequently ((tendsto_ratio hβ _ _ _ _ t).comp hlim)
  refine (hz.and_eventually ((eventually_subset_box (cube s 0)).and
    (eventually_subset_box (cube s (center s))))).mono fun N h => ?_
  obtain ⟨hn,h₁,h₂⟩ := h
  rw [Weak.twoEnds_eq, ← block_zero, ← block_center] at hn
  let a : ↥(box N) := ⟨0,h₁ (centre_mem _ _)⟩
  let b : ↥(box N) := ⟨center s,h₂ (centre_mem _ _)⟩
  have hd : Disjoint (block s N 0) (block s N (center s)) := by
    rw [block_zero, block_center]
    exact Weak.disjoint hs N
  refine le_trans (le_of_eq ?_) ((ratio_le_tau (freeGraph hβ (box N))
    (a := a) (b := b) (mem_block.mpr (centre_mem _ _)) (mem_block.mpr (centre_mem _ _))
      hd ht).trans hn)
  rw [← ratio_finite, block_image h₁, block_image h₂]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole
end
