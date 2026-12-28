module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Single.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Moving

/-! In the original table all the retained records are near the
center, and every extra signal used in the larger posterior is far.
Two more choices of annulus treat the long tuples beginning at the root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}
    {b : Bool} {x : Point 2} {g : SpinGroup 3} {L R E : ℝ} {n : ℕ}

def annularTV (ν : Grid.Law) (b : Bool) (L R δ : ℝ) (x : Point 2) (g : SpinGroup 3) : ℝ :=
  ∫ η, Height.Endpoint.tv ν (N.fixed W ν b R x g η).signal
    (N.singleBand b L δ true) (N.singleBand b L δ false) ∂Height.law.toMeasure

def SingleTV (ν : Grid.Law) (b : Bool) (L E : ℝ) : Prop :=
  ∀ x g, N.annularTV W ν b L L 1 x g ≤ E ∧
    ∀ δ, shellScale δ → N.annularTV W ν b L (N.depth b) δ x g ≤ E

theorem relative_root (g : SpinGroup 3) (R : ℝ) :
    N.relative g (Grid.Net.origin N.k R) = 0 := by
  simp only [relative,Grid.Net.origin,Grid.Net.relative,
    show Grid.embed 0 = 0 by ext; simp [Grid.embed],smul_zero,Grid.turn_zero]

theorem relative_included {η : Height.Label} {i : Fin n → Grid.Net.Index N.k L}
    (hi : Grid.Included (N.fixed W ν b L x g η) L n i) (a : Fin n) :
    ‖N.relative g (i a)‖ ≤ L := by
  obtain ⟨⟨hn,hr⟩,_,hd⟩ := hi
  have ht := hd a ⟨0,hn⟩
  rw [hr,Geometry.interaction_radius] at ht
  change radius (N.relative g (i a) - N.relative g (Grid.Net.origin N.k L)) ≤ L at ht
  rw [N.relative_root,sub_zero] at ht
  exact (Scaling.Collision.norm_le_radius _).trans ht

theorem omitted_relative (hL : 1 ≤ L) (hle : L ≤ R) (g : SpinGroup 3)
    {j : Grid.Net.Index N.k R} (hj : j ∉ Set.range (Grid.Net.includeIndex N.k hle)) :
    48 * L ≤ ‖N.relative g j‖ := by
  have hn : j.val ∉ Grid.Net.cells N.k L := fun h => hj ⟨⟨j.val,h⟩,rfl⟩
  have hk : 1 ≤ (N.k : ℝ) := by linarith [N.hk]
  have he : 100 * L < radius (N.relative g j) :=
    lt_of_not_ge (mt (Grid.Net.radial hk hL j.val g).mpr hn)
  have hh : 100 * L < 2 * ‖N.relative g j‖ :=
    he.trans_le (Scaling.Collision.Ring.radius_le_two_norm _)
  linarith only [hL,hh]

theorem fixed_support (hR : R ≤ N.depth b) (ν : Grid.Law) (x : Point 2)
    (g : SpinGroup 3) (η : Height.Label) (i : Grid.Net.Index N.k R) :
    let T := N.fixed W ν b R x g η
    (∀ u, DependsOn (T.signal (i,u)) (N.support b x g i : Set Site)) ∧
      (∀ t u, DependsOn (T.velocity i t u) (N.support b x g i : Set Site)) := by
  exact ⟨fun u => N.local_support W hR ν x g i _ none u,
    fun t u => N.local_support W hR ν x g i _ (some t) u⟩

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
