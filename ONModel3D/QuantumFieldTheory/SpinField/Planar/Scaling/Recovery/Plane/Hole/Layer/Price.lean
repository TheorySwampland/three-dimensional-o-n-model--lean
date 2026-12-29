module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Cut

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer

open Filter Finset UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Plane (Bit block data sample layer place block_union block_mono block_disjoint mem_block)
open Scaling.Equator.Plane.Limit (eventually_layer)
open Scaling.Equator.Prior.Square (shannon)

variable {ι : Type} [Fintype ι] (Y Z : ι → Region)

/-- The distance condition uses genuine sites of the full plane. -/
def room (r : ℕ → ℝ) (K s : ℝ) (i : ℕ) : Prop :=
  ∀ j, (∀ y ∈ Y j i, ‖place y‖ ≤ K * r i) ∧
    (∀ y ∈ Y j i, ∀ x ∉ Y j i ∪ Z j i, s * r i ≤ ‖place y - place x‖)

theorem price_bounded {l : Filter ℕ} {r : ℕ → ℝ} {K s : ℝ}
    (hs : 0 < s) (hr : Tendsto r l atTop) (hd : ∀ᶠ i in l, separated Y Z i)
    (hg : ∀ᶠ i in l, room Y Z r K s i) :
    ∃ C : ℝ, ∀ᶠ p in mesh l, (cut Y Z p).price (law p) univ ≤ C := by
  have h₁ (j : ι) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in mesh l,
      cmi (shannon (law p)) (block p.2.2 (Y j p.1)) (block p.2.2 (Z j p.1))
        (Patch.total p \ (block p.2.2 (Y j p.1) ∪ block p.2.2 (Z j p.1))) ≤ C := by
    refine Area.bounded l (fun i _ => Y j i) (fun i _ => Z j i) r (K := K) hs hr ?_
    filter_upwards [hd,hg] with i hi hgi
    filter_upwards [eventually_layer (Y j i),eventually_layer (Z j i)] with n hy hz
    exact ⟨hy,hz,hi.1 j,(hgi j).1,
      fun y h x hx => (hgi j).2 y h x (mem_sdiff.mp hx).2⟩
  choose C _ hC using h₁
  refine ⟨∑ j, C j, ?_⟩
  filter_upwards [eventually_all.mpr hC,eventually_fits Y Z hd] with p hcp hf
  refine sum_le_sum fun j _ => ?_
  rw [cut_Y hf,cut_Z hf]
  exact hcp j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer
end
