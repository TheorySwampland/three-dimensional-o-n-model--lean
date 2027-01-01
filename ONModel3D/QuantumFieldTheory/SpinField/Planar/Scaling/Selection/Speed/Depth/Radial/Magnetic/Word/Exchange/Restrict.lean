module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Description

/-! Uniform estimates on the subtype where both observations are positive descend to the original filter once that subtype is eventually visited. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset WordJet PowerSeries Reference Real
open Profile (Panel base)
open Meet (PositiveScale window depth)
open Meet.Mixing (mean)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X}
    {ι : Type} {l : Filter ι} {a : ι → ℝ}
    {B C c L H γ : ℝ} {D : ℕ}

open Meet.Graph

theorem descend {P Q : ι → Prop} (h : ∀ᶠ i in l, P i)
    (hu : ∀ᶠ i : Subtype P in comap Subtype.val l, Q i.val) : ∀ᶠ i in l, Q i := by
  filter_upwards [h,eventually_comap.mp hu] with i hi hh
  exact hh ⟨i,hi⟩ rfl

theorem lift {P : ι → Prop} {u : ι → Slot}
    (h : ∀ᶠ i in l, P i) (ha : PositiveScale l a)
    (he : Ordinary (comap (Subtype.val : Subtype P → ι) l)
      (a ∘ Subtype.val) (u ∘ Subtype.val) H c D) :
    Growth l a u ∧ Transfer l a u H c D := by
  let L := comap (Subtype.val : Subtype P → ι) l
  have ha' : PositiveScale L (a ∘ Subtype.val) :=
    ⟨tendsto_comap.eventually ha.pos,ha.zero.comp tendsto_comap⟩
  have hg := he.growth ha'
  have ht := he.transfer ha'
  refine ⟨⟨descend h hg.zero,?_⟩,⟨⟨fun m => descend h (ht.control.bounded m),?_⟩,
    descend h ht.stationary⟩⟩
  · intro j
    refine Asymptotics.isLittleO_iff.mpr fun ε he => descend h ?_
    exact (hg.positive j).bound he
  intro r
  filter_upwards [ht.control.accuracy r] with m hm
  exact descend h hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
