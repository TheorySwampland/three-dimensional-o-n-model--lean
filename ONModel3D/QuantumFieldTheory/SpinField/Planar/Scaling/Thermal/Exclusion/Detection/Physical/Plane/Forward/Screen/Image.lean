module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Screen.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Turn.Measure

/-! The letter error for an off-plane region is invariant under
a lattice symmetry, including the projection on the letter cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics
open Stiffness.Markov (reindex reindex_symm reindex_dependsOn measurable_reindex)
open Recovery.Cell (information)
open Recovery.Block.Compact (Joint)
open Recovery.Block.Variation (cell)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving turn_embedding)
open scoped Classical Topology

namespace Screen

variable {e : Equiv.Perm Site} {A B D : Set Site} {d : ℝ}
    {I : Type} {u : Patch.Spin → I} {H : Patch.Spin × Patch.Spin → ℝ}

theorem image_iff (e : Equiv.Perm Site) (A : Set Site) (x : Site) :
    e x ∈ e '' A ↔ x ∈ A := e.injective.mem_set_image

theorem inverse_iff (e : Equiv.Perm Site) (A : Set Site) (x : Site) :
    e.symm x ∈ A ↔ x ∈ e '' A := by rw [← image_iff e A,e.apply_symm_apply]

private theorem on_record (e : Equiv.Perm Site) (A : Set Site) :
    Measurable[information (e '' A),information A] (reindex (N := 2) e) := by
  rw [Recovery.Cell.information_eq,Recovery.Cell.information_eq]
  exact measurable_reindex (image_iff e A)

private theorem inverse_record (e : Equiv.Perm Site) (A : Set Site) :
    Measurable[information A,information (e '' A)] (reindex (N := 2) e.symm) := by
  rw [Recovery.Cell.information_eq,Recovery.Cell.information_eq]
  exact measurable_reindex (inverse_iff e A)

private theorem joint_image (hp : MeasurePreserving (reindex (N := 2) e) vacuum vacuum)
    (he : MeasurableEmbedding (reindex (N := 2) e))
    (h : Joint vacuum (information A) (information B) H) :
    Joint vacuum (information (e '' A)) (information (e '' B))
      (H ∘ Prod.map (reindex e) (reindex e)) := by
  refine ⟨h.measurable.comp (((on_record e A).comp measurable_fst).prodMk
    ((on_record e B).comp measurable_snd)),
    (hp.prod hp).integrable_comp_of_integrable h.integrable,
    fun _ => h.nonneg _,fun F hF hB => ?_⟩
  let G := F ∘ Prod.map (reindex e.symm) (reindex e.symm)
  have hg : Measurable[(information A).prod (information B)] G :=
    hF.comp (((inverse_record e A).comp measurable_fst).prodMk
      ((inverse_record e B).comp measurable_snd))
  have h₁ := hp.integral_comp he (fun σ => G (σ,σ))
  have h₂ := (hp.prod hp).integral_comp (he.prodMap he) (fun q => H q * G q)
  have h₃ (x y : Patch.Spin) : G (reindex e x,reindex e y) = F (x,y) := by
    change F (reindex e.symm (reindex e x),reindex e.symm (reindex e y)) = _
    rw [reindex_symm,reindex_symm]
  have h₄ (q : Patch.Spin × Patch.Spin) :
      G (Prod.map (reindex e) (reindex e) q) = F q := h₃ _ _
  simp_rw [h₃] at h₁
  simp_rw [h₄] at h₂
  exact h₁.trans ((h.test G hg fun _ => hB _).trans h₂.symm)

private theorem project_image (hp : MeasurePreserving (reindex (N := 2) e) vacuum vacuum)
    (he : MeasurableEmbedding (reindex (N := 2) e))
    (u : Patch.Spin → I) (H : Patch.Spin × Patch.Spin → ℝ) (q : Patch.Spin × Patch.Spin) :
    Recovery.Block.Variation.project vacuum (u ∘ reindex e) (H ∘ Prod.map (reindex e) (reindex e)) q =
      Recovery.Block.Variation.project vacuum u H (Prod.map (reindex e) (reindex e) q) := by
  let E := cell u (u (reindex e q.1))
  exact congrArg₂ (· / ·)
    (hp.setIntegral_preimage_emb he (fun σ => H (σ,reindex e q.2)) E)
    (congrArg ENNReal.toReal (hp.measure_preimage_emb he E))

theorem Accurate.image [MeasurableSpace I]
    (h : Accurate A B u d) (hp : MeasurePreserving (reindex (N := 2) e) vacuum vacuum)
    (he : MeasurableEmbedding (reindex (N := 2) e)) :
    Accurate (e '' A) (e '' B) (u ∘ reindex e) d := by
  obtain ⟨hu,H,hH,hh⟩ := h
  refine ⟨hu.comp (on_record e A),_,joint_image hp he hH,?_⟩
  simp_rw [project_image hp he u H]
  exact ((hp.prod hp).integral_comp (he.prodMap he)
    (fun q => |H q - Recovery.Block.Variation.project vacuum u H q|)).trans_le hh

end Screen

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
