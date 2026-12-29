module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Table

/-! When the root is absent the entire exterior report factors
from the central table at a fixed field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical MeasureTheory Reference Meet Meet.Reading Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (extent)
open Equator.Rigid (normalizedLaw)
open Overlap Finset
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [Nonempty A] {r n : ℕ} {J : Channel (width r) A}

variable {S T : Finset Site}

omit [Nonempty A] in
private theorem outside (hc : Mixing.Interior J) (hn : n ≤ r)
    (i : Site) (hi : i ≠ 0) (d : ↥J.cell) (z : ↥(box n)) :
    width r • i + d.val ≠ z.val := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hi
  have hd := hc d.val d.property k
  have hz := z.property
  rw [StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff] at hz
  specialize hz k
  have hd' : |d.val k| ≤ (r:ℤ) := by
    unfold width at hd
    push_cast at hd
    omega
  rw [abs_le] at hd'
  intro he
  have he' := congrFun he k
  rw [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul] at he'
  change i k ≠ 0 at hk
  have hb : (width r:ℤ) = 2*r+1 := by simp [width]
  rcases lt_or_gt_of_ne hk with hl|hl
  · have hu := mul_le_mul_of_nonneg_left (show i k ≤ -1 by omega)
      (Int.natCast_nonneg (width r))
    rw [mul_neg_one] at hu
    omega
  have hu := mul_le_mul_of_nonneg_left (show 1 ≤ i k by omega)
    (Int.natCast_nonneg (width r))
  rw [mul_one] at hu
  omega

theorem remote_table (hc : Mixing.Interior J) (hn : n ≤ r)
    (h : J.support S ⊆ T) (ht : box n ⊆ T)
    (P : Site → UniqueCFT.Report.Law A) (hs : 0 ∉ S) (x : ↥S → A)
    (f : (↥(box n) → A) → ℝ) :
    (∑ y : ↥T → A, (∏ j : ↥T, (P j.val).mass (y j)) *
      (f (Reading.project ht y) * (J.block S (Reading.project h y)).mass x)) =
      (UniqueCFT.Report.Law.array (fun j : ↥(box n) => P j.val)).mean f *
        ∏ k : ↥S, (chances J P k.val).mass (x k) := by
  let E : ↥(box n) ↪ ↥T :=
    ⟨fun j => ⟨j.val,ht j.property⟩, fun _ _ he => Subtype.ext
      (congrArg (fun x : ↥T => x.val) he)⟩
  have he (k : ↥S) (_ : k ∈ univ) (y z : ↥T → A)
      (hy : ∀ j ∉ Set.range (port h k), y j = z j) :
      f (y ∘ E) = f (z ∘ E) := by
    apply congrArg f
    funext j
    refine hy _ ?_
    rintro ⟨w,hw⟩
    exact outside hc hn k.val (fun hk => hs (hk ▸ k.property)) w j (congrArg Subtype.val hw)
  have hu := remote hc h P x (fun y => f (y ∘ E)) univ he
  rw [marginal _ E f] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
