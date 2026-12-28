module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cell.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Support

/-! Label and site of each white coordinate in the two halves of a pulse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

open Height.Distance

variable {I : Type} (N : Nets) (r : ℕ) (ω : Nets.Sample)
    (j : I → Nets.Label) (A B : Finset I)

abbrev Coordinate := Cell.Row N r ω j A ⊕ Cell.Row N r ω j B

def position : Coordinate N r ω j A B → Site :=
  Sum.elim (Cell.site N r ω j A) (Cell.site N r ω j B)

def label : Coordinate N r ω j A B → I :=
  Sum.elim (fun k => k.1.val) (fun k => k.1.val)

def amplitude (ν : Grid.Law) (b : Bool) (z : Profile) :
    Coordinate N r ω j A B → ℝ :=
  Sum.elim (Cell.amp N ν r ω b j A z) (Cell.amp N ν r ω b j B z)

theorem amplitude_eq (ν : Grid.Law) (b : Bool) (z : Profile) (k : Coordinate N r ω j A B) :
    amplitude N r ω j A B ν b z k =
      Real.sqrt (Block.precision N ν ω b z (j (label N r ω j A B k))) := by
  cases k <;> rfl

theorem amplitude_nonneg (ν : Grid.Law) (b : Bool) (z : Profile)
    (k : Coordinate N r ω j A B) : 0 ≤ amplitude N r ω j A B ν b z k := by
  rw [amplitude_eq]
  exact Real.sqrt_nonneg _

theorem white_eq (ν : Grid.Law) (b : Bool) (z : Profile) (k : Coordinate N r ω j A B)
    (i : Fin 2) (σ : SpinConfiguration 2) :
    amplitude N r ω j A B ν b z k * coord i (position N r ω j A B k) σ =
      Sum.elim (fun u => Cell.white N ν r ω b j A z (u,i) σ)
        (fun u => Cell.white N ν r ω b j B z (u,i) σ) k := by
  cases k <;> rfl

variable {N r ω j A B}

theorem label_mem {D : Finset I} (ha : A ⊆ D) (hb : B ⊆ D)
    (k : Coordinate N r ω j A B) : label N r ω j A B k ∈ D := by
  rcases k with k | k
  · exact ha k.1.property
  exact hb k.1.property

theorem position_mem (k : Coordinate N r ω j A B) :
    position N r ω j A B k ∈ Cell.sites N r ω (j (label N r ω j A B k)) := by
  rcases k with k | k <;> exact k.2.property

private theorem row_eq {k l : Cell.Row N r ω j A}
    (hi : k.1.val = l.1.val) (hx : k.2.val = l.2.val) : k = l := by
  rcases k with ⟨i,x⟩
  rcases l with ⟨i',x'⟩
  have he : i = i' := Subtype.ext hi
  subst i'
  exact congrArg (Sigma.mk i) (Subtype.ext hx)

theorem coordinate_eq (hab : Disjoint A B) {k l : Coordinate N r ω j A B}
    (hi : label N r ω j A B k = label N r ω j A B l)
    (hx : position N r ω j A B k = position N r ω j A B l) : k = l := by
  rcases k with k | k <;> rcases l with l | l
  · exact congrArg Sum.inl (row_eq hi hx)
  · have h : k.1.val = l.1.val := hi
    exact (Finset.disjoint_left.mp hab (h ▸ k.1.property) l.1.property).elim
  · have h : k.1.val = l.1.val := hi
    exact (Finset.disjoint_left.mp hab (h.symm ▸ l.1.property) k.1.property).elim
  exact congrArg Sum.inr (row_eq hi hx)

theorem twice {D : Finset I} (ha : A ⊆ D) (hb : B ⊆ D) (hab : Disjoint A B)
    (hj : Set.InjOn j (D : Set I)) : Twice (position N r ω j A B) := by
  intro z
  refine le_trans (Finset.card_le_card_of_injOn (label N r ω j A B) ?_ ?_)
    (Block.owners_card hj N ω z)
  · intro k hk
    have he : position N r ω j A B k = z := (Finset.mem_filter.mp hk).2
    refine Block.mem_owners.mpr ⟨label_mem ha hb k, ?_⟩
    rw [← he]
    exact (Cell.mem_sites.mp (position_mem k)).2
  intro k hk l hl hi
  exact coordinate_eq hab hi ((Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hl).2.symm)

variable {c v : Site} {b : Bool} {L : ℕ} {D : Finset I}

theorem position_inside (hp : Block.Panel N r ω b j D c L v) (ha : A ⊆ D) (hb : B ⊆ D)
    (k : Coordinate N r ω j A B) :
    position N r ω j A B k ∈ move (Block.center c L v) (box (7 * Block.width L)) := by
  have hm := label_mem ha hb k
  obtain ⟨hz,hk⟩ := Cell.mem_sites.mp (position_mem k)
  exact Block.Band.support_subset hp (Finset.Subset.refl D)
    (Block.Band.mem_support.mpr ⟨hz,_,Block.mem_owners.mpr ⟨hm,hk⟩⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost
end
