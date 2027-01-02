module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Cost.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Priced
import Mathlib.Tactic.Positivity

/-! Both the number of sites and the complete enlarged volume of their annuli are paid by the original graph size, uniformly in the retained level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Network
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Geometry (radius_smul)
open Network.Diagram (radius_triangle radius_distance_comm)
open Magnetic.Word.Geometry (scene Ready)
open Network.Flow.Mark (Book)
open Seed (Stencil)
open Survey (Index)
open scoped Classical

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {w : Contact.Words t}
    {m g j : ℕ} {ε a : ℝ}

open Cost (volumePrice enlargement survey enlargement_pos volumePrice_nonneg)
open Contact (marks)

theorem survey_expense [Fintype κ] (hm : F.period = (width m:ℝ)) (hτ : b.unit.val ≤ 1)
    (hg : 0 < g) (hε : 16 ≤ (g:ℝ)*ε) :
    ∃ P ≥ (1:ℝ), ∀ t : F.Tone, ∀ j w, Ready ε t j w →
      (∀ i, 128 ≤ scale m g ((marks b t j w).get i)) →
        Product.cost m g (marks b t j w).get ≤ P*F.size t := by
  have he := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 16).trans_le hε) (Nat.cast_nonneg _)
  obtain ⟨L,hL,hl⟩ := Geometry.length he F
  refine ⟨L+volumePrice F (enlargement m g b.unit),hL.trans (le_add_of_nonneg_right
    (volumePrice_nonneg _ (enlargement_pos m hg b.unit).le)),fun t j w hw h => ?_⟩
  have hc : (Fintype.card (Index (marks b t j w)) : ℝ) ≤ L*F.size t := by
    change (Fintype.card (Fin (marks b t j w).length) : ℝ) ≤ _
    rw [Fintype.card_fin,Contact.marks_length]
    exact hl t j w hw
  rw [add_mul]
  exact add_le_add hc (survey hm hτ hg hw h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
