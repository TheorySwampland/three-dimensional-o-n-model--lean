module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Primary

/-!
# One joint energy and spin in the prescribed lattice type

The dilation and the Casimir preserve the polarization subspace.
After selecting an energy there, select a Casimir eigenvector in that
energy slice. The spin label uses the larger rotation-invariant level.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

variable {c : Part} {m : ℕ}

namespace Class

open Grading

variable {E : Type} [AddCommGroup E] [Module ℝ E] {L U : Submodule ℝ E}
    {H : ℝ → Form E} {B : Form E} {A : Action E} {x : E} {d : ℝ}
    {J : Tier.Space → Module.End ℝ E}

theorem common (hb : A.Radial B) (h : A.Law)
    [FiniteDimensional ℝ L] (hul : U ≤ L)
    (hd : ∀ x ∈ U, A.D x ∈ U) (hc : ∀ x ∈ U, A.casimir x ∈ U)
    (hr : ∀ i x, x ∈ L → A.T i x ∈ L) (hx : x ∈ U) (hx' : x ≠ 0) :
    ∃ (y : E) (d : ℝ) (m : ℕ), y ∈ U ∧ y ≠ 0 ∧ A.D y = d • y ∧ A.Spin m y := by
  let D : Module.End ℝ U := A.D.restrict hd
  have : Nontrivial U := ⟨⟨⟨x,hx⟩,0,fun he => hx' (congrArg Subtype.val he)⟩⟩
  have : FiniteDimensional ℝ U := Submodule.finiteDimensional_of_le hul
  obtain ⟨d, w, hw, hD⟩ :=
    (hb.toPositive.restrict U).exists_eigen D (fun x y => hb.symmetric h x y)
  let V := U ⊓ Module.End.eigenspace A.D d
  have hwV : (w : E) ∈ V :=
    ⟨w.property, Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hD)⟩
  have hV (y : E) (hy : y ∈ V) : A.D y = d • y :=
    Module.End.mem_eigenspace_iff.mp hy.2
  have hmap (y : E) (hy : y ∈ V) : A.casimirMap y ∈ V := by
    refine ⟨hc _ hy.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [Action.casimirMap_apply, ← h.casimir_D, hV y hy, ← Action.casimirMap_apply, map_smul, Action.casimirMap_apply]
  let C : Module.End ℝ V := A.casimirMap.restrict hmap
  have : Nontrivial V :=
    ⟨⟨⟨w, hwV⟩, 0, fun he => hw (Subtype.ext (congrArg (fun t : V => (t : E)) he))⟩⟩
  obtain ⟨b, y, hy, hC⟩ :=
    (hb.toPositive.restrict V).exists_eigen C (fun x y => hb.casimir_symm h x y)
  have hne : (y : E) ≠ 0 := fun he => hy (Subtype.ext he)
  have he : A.casimir y = b • (y : E) := congrArg Subtype.val hC
  obtain ⟨m, hm⟩ := hb.spin_of_casimir h hne he L (hul y.property.1) hr
  exact ⟨y, d, m, y.property.1, hne, hV _ y.property, hm⟩

open Module.End Tier

def block (L : Submodule ℝ E) (J : Tier.Space → Module.End ℝ E) (c : Part) : Submodule ℝ E :=
  L ⊓ (eigenspace (J (basis 0)) (Tier.sign c) ⊓
    (eigenspace (J (basis 1)) (Tier.sign c) ⊓
      (eigenspace (J (basis 2)) 1 ⊓ eigenspace (J face) (-Tier.sign c))))

theorem block_mem (hx : x ∈ L) (ha : Aligned J c x) : x ∈ block L J c :=
  ⟨hx, mem_eigenspace_iff.mpr ha.first, mem_eigenspace_iff.mpr ha.second,
    mem_eigenspace_iff.mpr (ha.third.trans (one_smul ℝ x).symm), mem_eigenspace_iff.mpr ha.diagonal⟩

theorem aligned (hx : x ∈ block L J c) (hne : x ≠ 0) : Aligned J c x :=
  ⟨hne, mem_eigenspace_iff.mp hx.2.1, mem_eigenspace_iff.mp hx.2.2.1,
    (mem_eigenspace_iff.mp hx.2.2.2.1).trans (one_smul ℝ x),
    mem_eigenspace_iff.mp hx.2.2.2.2⟩

theorem block_map (F : Module.End ℝ E) (hf : ∀ x ∈ L, F x ∈ L)
    (hm : ∀ a, Normal a → ∀ x, J a (F x) = F (J a x))
    (hx : x ∈ block L J c) : F x ∈ block L J c := by
  have h {a : Tier.Space} {t : ℝ} (ha : Normal a) (he : x ∈ eigenspace (J a) t) :
      F x ∈ eigenspace (J a) t := by
    rw [mem_eigenspace_iff, hm a ha, mem_eigenspace_iff.mp he, map_smul]
  exact ⟨hf _ hx.1, h (.coord 0) hx.2.1, h (.coord 1) hx.2.2.1,
    h (.coord 2) hx.2.2.2.1, h .diagonal hx.2.2.2.2⟩

end Class

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
