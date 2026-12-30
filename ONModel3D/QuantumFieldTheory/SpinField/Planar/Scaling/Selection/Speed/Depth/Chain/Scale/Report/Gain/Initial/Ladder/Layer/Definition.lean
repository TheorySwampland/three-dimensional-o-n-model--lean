module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Site

/-! Cells of a white table which may overlap twice, as for two tables on
cells of different size. The precision of a site is the sum over the
cells that contain it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory Filter Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Equator.Window
open Recovery.Letter
open Recovery.Letter.White hiding Test
open scoped ENNReal Classical

variable {I : Type}

structure Layered (ν : Grid.Law) (M d : ℝ) (c : Site) (L : ℕ) (v : Site)
    [Fintype I] (C : I → Finset Site) (A B : Finset I) (w : I → ℝ)
    (Y : Bool → Ramp.Panel) : Prop where
  split : A ∪ B = univ
  separate : Disjoint A B
  twice : ∀ x, #{i | x ∈ C i} ≤ 2
  cover : ∀ i, C i ⊆ Block.ball c L v 3
  small : ∀ i, ∀ x ∈ C i, ∀ z ∈ C i, ‖x-z‖ ≤ d * Block.width L
  inner : ∀ i ∈ A, C i ⊆ Block.centralBox c L v
  outer : ∀ i ∈ B, C i ⊆ Block.distantBox c L v
  positive : ∀ i, 0 < w i
  bound : ∀ i, w i ^ 2 ≤ M / boxSum ν (Block.width L)
  support : ∀ e : Bool, (Y e).support = (if e then B else A).biUnion C
  weight : ∀ e : Bool, ∀ x ∈ (Y e).support, (Y e).weight x / boxSum ν (Block.width L) =
    ∑ i ∈ (if e then B else A) with x ∈ C i, w i ^ 2

variable [Fintype I] {C : I → Finset Site} {A B : Finset I} {ν : Grid.Law} {M d : ℝ} {c v : Site}
    {L : ℕ} {w : I → ℝ} {Y : Bool → Ramp.Panel}

omit [Fintype I] in
theorem label_injective (hd : Disjoint A B) (x : Site) :
    Set.InjOn (label C A B) {k | position C A B k = x} := by
  rintro (⟨⟨i,hi⟩,y⟩ | ⟨⟨i,hi⟩,y⟩) hk (⟨⟨j,hj⟩,z⟩ | ⟨⟨j,hj⟩,z⟩) hl h
  · obtain rfl : i = j := h
    exact congrArg Sum.inl (congrArg (Sigma.mk _) (Subtype.ext (hk.trans hl.symm)))
  · obtain rfl : i = j := h
    exact (disjoint_left.mp hd hi hj).elim
  · obtain rfl : i = j := h
    exact (disjoint_left.mp hd hj hi).elim
  · obtain rfl : i = j := h
    exact congrArg Sum.inr (congrArg (Sigma.mk _) (Subtype.ext (hk.trans hl.symm)))

variable (h : Layered ν M d c L v C A B w Y)

include h

theorem Layered.position_twice : Pulse.Cost.Twice (position C A B) := by
  intro x
  refine (card_le_card_of_injOn (label C A B) (fun k hk => ?_) fun k hk l hl he => ?_).trans (h.twice x)
  · have hx := (mem_filter.mp hk).2
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,hx ▸ position_mem C A B k⟩)
  · exact label_injective h.separate x (mem_filter.mp hk).2 (mem_filter.mp hl).2 he

theorem Layered.local_signal (hd : d ≤ 1) (u : I × Fin 2) : Block.Local L (signal C w u) := by
  refine ⟨C u.1, ?_, fun x hx z hz => (h.small _ x hx z hz).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hd)⟩
  intro σ τ he
  exact congrArg ((Real.sqrt (C u.1).card)⁻¹ * ·)
    (sum_congr rfl fun x hx => by rw [he x hx])

theorem Layered.position_inside (k : Coordinate C A B) :
    position C A B k ∈ move (Block.center c L v) (box (7 * Block.width L)) :=
  Block.Band.ball_subset_domain (by decide : 3 ≤ 4) (h.cover _ (position_mem C A B k))

theorem Layered.coordinate_card :
    (Fintype.card (Coordinate C A B) : ℝ) ≤ 16000 * (Block.width L : ℝ)^3 := by
  let V := move (Block.center c L v) (box (7 * Block.width L))
  have hx := Pulse.Cost.sum_twice (f := fun _ => (1:ℝ)) h.position_inside
    h.position_twice (fun _ => zero_le_one)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hx
  have hc := Bridge.Overlap.total_bound (Block.width_pos L) (Subset.refl V)
  exact hx.trans ((mul_le_mul_of_nonneg_left hc zero_le_two).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
