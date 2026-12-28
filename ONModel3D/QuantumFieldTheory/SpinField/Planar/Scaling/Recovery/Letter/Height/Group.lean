module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height.Definition

/-! A height cell touching a middle third is entirely in the
corresponding band. The same cell cannot move with two coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open Letter.Window (Near)
open scoped ENNReal

open Mesh.Height.Minimum (cube mem_cube measurable_cube volume_cube)
open Block.Band (main mid unit start stop margin)
open Block (center width)
open Classical

variable {I : Type} [Fintype I]
    {n L : ℕ} {c v : Site} {C : Near × I → Finset Site} {tag : Near × I → Bool}
    {m δ : ℝ}

def hit (n : ℕ) (c : Site) (L : ℕ) (v : Site) (C : Near × I → Finset Site)
    (tag : Near × I → Bool) (i : Near × I) (k : Fin n) : Prop :=
  ∃ x ∈ C i, mid (center c L v) (width L) (tag i) k x

def amount (c : Site) (L : ℕ) (v : Site) (C : Near × I → Finset Site)
    (tag : Near × I → Bool) (i : Near × I) (u : Fin n → ℝ) : ℝ :=
  ∑ k, if hit n c L v C tag i k then u k else 0

theorem Test.inside (h : Test n c L v C tag) {i : Near × I} {k : Fin n}
    (hk : hit n c L v C tag i k) {x : Site} (hx : x ∈ C i) :
    main (center c L v) (width L) (tag i) k x := by
  obtain ⟨z,hz,hm⟩ := hk
  exact Block.Band.near_main hm (h.small i x hx z hz)

theorem Test.amount_eq (h : Test n c L v C tag) {i : Near × I} {k : Fin n}
    (hk : hit n c L v C tag i k) (u : Fin n → ℝ) :
    amount c L v C tag i u = u k := by
  have ex : (C i).Nonempty := by
    obtain ⟨z,hz,_⟩ := hk
    exact ⟨z,hz⟩
  obtain ⟨z,hz⟩ := ex
  unfold amount
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _),ite_eq_left hk]
  intro l _ hne
  exact ite_eq_right fun hl =>
    hne (Block.Band.unique (h.inside hl hz) (h.inside hk hz)).2

theorem Test.amount_mem (h : Test n c L v C tag) (i : Near × I)
    {u : Fin n → ℝ} (hu : u ∈ cube (Fin n)) :
    amount c L v C tag i u ∈ Set.Icc (0:ℝ) 1 := by
  by_cases he : ∃ k, hit n c L v C tag i k
  · obtain ⟨k,hk⟩ := he
    rw [h.amount_eq hk]
    exact mem_cube.mp hu k
  simp [amount,not_exists.mp he]

theorem Test.middle (h : Test n c L v C tag) {b : Bool} {k : Fin n} {x : Site}
    (hx : mid (center c L v) (width L) b k x) :
    ∃ i, x ∈ C i ∧ tag i = b ∧ hit n c L v C tag i k := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (h.cover.symm ▸ Block.Band.mid_ball hx)
  have he := h.side b k x (Block.Band.mid_main hx) i hi
  exact ⟨i,hi,he,x,hi,he.symm ▸ hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height
end
