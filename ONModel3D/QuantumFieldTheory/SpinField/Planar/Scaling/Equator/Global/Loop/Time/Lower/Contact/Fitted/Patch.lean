module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fitted.Definition

/-! The two patches of a fitted joint record both lie in the available digit set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Light

variable {V : Ultrafilter Index} {P Q : Patch}

theorem patch_fit (h : ∀ᶠ p : Index in V, P p.1 p.2.1 ∪ Q p.1 p.2.1 ⊆ Plane.layer p.2.1) :
    ∀ᶠ p in V, P.bits p ⊆ Patch.total p :=
  h.mono fun _ hp => Finset.subset_union_left.trans (P.fits Q hp)

theorem remove_fit (h : ∀ᶠ p : Index in V, P p.1 p.2.1 ∪ Q p.1 p.2.1 ⊆ Plane.layer p.2.1) :
    ∀ᶠ p in V, (P.remove Q).bits p ⊆ Patch.total p :=
  h.mono fun _ hp => Finset.subset_union_right.trans (P.fits Q hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
