module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Overlap.Joint

/-! For a report with the root present, the only unreduced factor is
the joint root moment. No conditional independence is assumed for the
stationary letter law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Overlap

open Reference MeasureTheory Meet.Reading
open UniqueCFT.Report (Law)
open Finset
open scoped Classical


open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet StatisticalMechanics
open Stress

variable {A : Type} [Fintype A] [Nonempty A] {r n : ℕ} {J : Channel (width r) A}


variable {S T : Finset Site}

theorem local_joint (hc : Mixing.Interior J) (h : J.support S ⊆ T) {u a : ℝ}
    (hi : ∀ j ∈ J.cell, ‖j‖ + 1/2 ≤ (width r:ℝ)*a)
    (hn : 0 < a ∧ a + 2*((n:ℝ)+1)/(width r:ℝ) < u ∧ u < 1/2)
    (i : ↥(box r)) (ht : region J n i.val ⊆ T)
    (P : Site → Law A) (hs : 0 ∈ S) (x : ↥S → A) (f : (↥(box n) → A) → ℝ) :
    (∑ y : ↥T → A, (∏ j : ↥T, (P j.val).mass (y j)) *
      (f (Reading.project ht y ∘ slot J n i.val) *
        (J.block S (Reading.project h y)).mass x)) =
      joint J P i.val f (x ⟨0,hs⟩) *
        ∏ k ∈ univ.erase (⟨0,hs⟩ : ↥S), (chances J P k.val).mass (x k) := by
  let k₀ : ↥S := ⟨0,hs⟩
  let D : ↥(region J n i.val) ↪ ↥T :=
    ⟨fun j => ⟨j.val,ht j.property⟩, fun _ _ he => Subtype.ext
      (congrArg (fun x : ↥T => x.val) he)⟩
  let score (w : ↥(region J n i.val) → A) :=
    f (w ∘ slot J n i.val) * (J.rule (w ∘ root J n i.val)).mass (x k₀)
  have he (k : ↥S) (hk : k ∈ univ.erase k₀) (y z : ↥T → A)
      (hy : ∀ j ∉ Set.range (port h k), y j = z j) :
      score (y ∘ D) = score (z ∘ D) := by
    apply congrArg score
    funext j
    refine hy _ ?_
    rintro ⟨w,hw⟩
    have hn' : k.val ≠ 0 := fun h => (mem_erase.mp hk).1 (Subtype.ext h)
    have hp : width r • k.val + w.val = j.val := congrArg Subtype.val hw
    exact no_other hc hi hn k.val hn' w i (hp.symm ▸ j.property)
  have hu := remote hc h P x (fun y => score (y ∘ D)) (univ.erase k₀) he
  rw [marginal _ D score] at hu
  refine Eq.trans ?_ hu
  refine sum_congr rfl fun y _ => congrArg (_ * ·) ?_
  change f _ * ∏ k : ↥S, (J.rule (y ∘ port h k)).mass (x k) = _
  rw [← mul_prod_erase _ _ (mem_univ k₀),← mul_assoc]
  have hz : y ∘ port h k₀ = y ∘ D ∘ root J n i.val := by
    funext j
    apply congrArg y
    exact Subtype.ext (show width r • (0 : Site) + j.val = j.val by rw [smul_zero,zero_add])
  rw [hz]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Overlap
end
