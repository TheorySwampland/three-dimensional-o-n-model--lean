module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Cut

/-! # Each site contributes at most one white row -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White

open MeasureTheory Filter Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open scoped ENNReal Classical

variable {I : Type} {C : I → Finset Site} {A B : Finset I}

theorem site_injective (hc : Pairwise fun i j => Disjoint (C i) (C j)) :
    Function.Injective (site C A) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change x.val = y.val at h
  have he : i = j := by
    refine Subtype.ext (by_contra fun hn => disjoint_left.mp (hc hn) x.property ?_)
    rw [h]
    exact y.property
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext h)

theorem position_injective (hc : Pairwise fun i j => Disjoint (C i) (C j))
    (hd : Disjoint A B) : Function.Injective (position C A B) := by
  have hh (k : Row C A) (l : Row C B) : site C A k ≠ site C B l := by
    have hi : k.1.val ≠ l.1.val := fun h =>
      disjoint_left.mp hd (h ▸ k.1.property) l.1.property
    intro h
    exact disjoint_left.mp (hc hi) k.2.property ((show k.2.val = l.2.val from h).symm ▸ l.2.property)
  rintro (k|k) (l|l) h
  · exact congrArg Sum.inl (site_injective hc h)
  · exact (hh k l h).elim
  · exact (hh l k h.symm).elim
  exact congrArg Sum.inr (site_injective hc h)

theorem twice (hc : Pairwise fun i j => Disjoint (C i) (C j)) (hd : Disjoint A B) :
    Pulse.Cost.Twice (position C A B) := by
  intro x
  apply le_trans _ (by decide : 1 ≤ 2)
  exact card_le_one.mpr fun _ hk _ hl =>
    position_injective hc hd ((mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm)


variable [Fintype I] {ν : Grid.Law} {M d : ℝ} {c v : Site} {L : ℕ}
    {w : I → ℝ} {Y : Bool → Ramp.Panel} (h : Test ν M d c L v C A B w Y)

include h

theorem Test.local_signal (hd : d ≤ 1) (u : I × Fin 2) : Block.Local L (signal C w u) := by
  refine ⟨C u.1, ?_, fun x hx z hz => (h.small _ x hx z hz).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hd)⟩
  intro σ τ he
  exact congrArg ((Real.sqrt (C u.1).card)⁻¹ * ·)
    (sum_congr rfl fun x hx => by rw [he x hx])

theorem Test.position_inside (k : Coordinate C A B) :
    position C A B k ∈ move (Block.center c L v) (box (7 * Block.width L)) :=
  Block.Band.ball_subset_domain (by decide : 3 ≤ 4) (h.cover _ (position_mem C A B k))

theorem Test.coordinate_card :
    (Fintype.card (Coordinate C A B) : ℝ) ≤ 16000 * (Block.width L : ℝ)^3 := by
  let V := move (Block.center c L v) (box (7 * Block.width L))
  have hx := Pulse.Cost.sum_twice (f := fun _ => (1:ℝ)) h.position_inside
    (twice h.cells h.separate) (fun _ => zero_le_one)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hx
  have hc := Bridge.Overlap.total_bound (Block.width_pos L) (Subset.refl V)
  exact hx.trans ((mul_le_mul_of_nonneg_left hc zero_le_two).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White
end
