module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Continuous.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Cut.Continuous
import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ball
import Mathlib.Tactic.Abel

/-! The one-cut bound is uniform in the center of the peeled box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Recovery.Block.Compact.Cut (finite)
open Stiffness.Walk (mem_ball)

local notation "Ω" => SpinConfiguration 2
local notation "free" => Recovery.Block.Compact.Cut.law

private theorem recenter_mem (o x : Site) (V : Finset Site) :
    x ∈ move (-o) V ↔ o+x ∈ V := by
  simpa only [neg_add_cancel_left] using (mem_move (-o) (o+x) (Λ := V))

private theorem recenter_move (o : Site) (V : Finset Site) : move (-o) (move o V) = V := by
  ext x
  rw [recenter_mem,mem_move]

private theorem recenter_sdiff (o : Site) (V D : Finset Site) :
    move (-o) (V \ D) = move (-o) V \ move (-o) D := by
  ext x
  simp only [recenter_mem,Finset.mem_sdiff]

theorem move_box_mono (o : Site) {r s : ℕ} (h : r ≤ s) :
    move o (box r) ⊆ move o (box s) :=
  fun _ hx => mem_ball.mpr ((mem_ball.mp hx).trans (by exact_mod_cast h))

private theorem depends_recenter (o : Site) {S : Finset Site} {f : Ω → ℝ}
    (hf : DependsOn f (S : Set Site)) :
    DependsOn (fun σ => f (shift (-o) σ)) (move (-o) S : Set Site) := by
  intro σ τ h
  apply hf
  intro x hx
  exact h (-o+x) ((mem_move (-o) x).mpr hx)

/-- Peel one thick box while keeping all other readings in the free exterior. -/
theorem cut_at_center :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (o : Site) {r : ℕ} {V B : Finset Site}, 1 ≤ r →
      move o (box (4*r)) ⊆ V → B ⊆ V →
      (∀ x ∈ move o (box (2*r)), ∀ y ∈ B, 4*(r:ℝ) ≤ ‖x-y‖) →
      ∀ f g : Ω → ℝ, Continuous f → Continuous g → (∀ σ, 0 ≤ f σ) → (∀ σ, 0 ≤ g σ) →
      DependsOn f (move o (box r) : Set Site) → DependsOn g (B : Set Site) →
      (∫ σ, f σ * g σ ∂(free V).toMeasure) ≤ C *
        (∫ σ, f σ ∂(free (move o (box (4*r)))).toMeasure) *
        ∫ σ, g σ ∂(free (V \ move o (box (4*r)))).toMeasure := by
  obtain ⟨C,hC,hcut⟩ := finite Current.bounded_twist 2
  refine ⟨C,hC,fun o {r V B} hr hDV hBV hgap f g hf hg hfp hgp hfd hgd => ?_⟩
  let D := move o (box (4*r))
  let f' (σ : Ω) := f (shift (-o) σ)
  let g' (σ : Ω) := g (shift (-o) σ)
  let F (σ τ : Ω) := f' σ * g' τ
  have hV₀ : box (4*r) ⊆ move (-o) V := by
    intro x hx
    exact (recenter_mem o x V).mpr (hDV ((mem_move o x).mpr hx))
  have hV' : (move (-o) V).Nonempty :=
    ⟨0,hV₀ (Critical.mem_box_norm.mpr (by simp))⟩
  have hB' : move (-o) B ⊆ move (-o) V :=
    fun x hx => (recenter_mem o x V).mpr (hBV ((recenter_mem o x B).mp hx))
  have hsep (x : Site) (hx : x ∈ box (2*r)) (y : Site) (hy : y ∈ move (-o) B) :
      4*(r:ℝ) ≤ ‖x-y‖ := by
    have h := hgap (o+x) ((mem_move o x).mpr hx) (o+y) ((recenter_mem o y B).mp hy)
    rwa [show o+x-(o+y) = x-y by abel] at h
  have hf' : Continuous f' := hf.comp (continuous_shift (-o))
  have hg' : Continuous g' := hg.comp (continuous_shift (-o))
  have hC' : Continuous F.uncurry := (hf'.comp continuous_fst).mul (hg'.comp continuous_snd)
  have hfd' : DependsOn f' (box (2*r) : Set Site) := by
    have h := depends_recenter o
      (hfd.mono (Finset.coe_subset.mpr (move_box_mono o (show r ≤ 2*r by omega))))
    simpa only [recenter_move] using h
  have hgd' : DependsOn g' (move (-o) B : Set Site) := depends_recenter o hgd
  have hthick : Recovery.Block.Compact.Cut.thick (box (2*r)) (2*r) ⊆ move (-o) V :=
    (thick_box r).symm ▸ hV₀
  have h := hcut hr (A := box (2*r)) Finset.Subset.rfl hsep hV' hthick hB' F hC'
    (fun σ τ => mul_nonneg (hfp _) (hgp _))
    (fun τ _ _ he => congrArg (· * g' τ) (hfd' he))
    (fun σ _ _ he => congrArg (f' σ * ·) (hgd' he))
  rw [thick_box] at h
  change (∫ σ, f' σ * g' σ ∂(free (move (-o) V)).toMeasure) ≤ C *
    ∫ σ, ∫ τ, f' σ * g' τ ∂(free (move (-o) V \ box (4*r))).toMeasure
      ∂(free (box (4*r))).toMeasure at h
  simp_rw [integral_const_mul] at h
  rw [integral_mul_const] at h
  have hP := Return.Rank.integral_recenter o V (hf.mul hg)
  have hF := Return.Rank.integral_recenter o D hf
  have hG := Return.Rank.integral_recenter o (V \ D) hg
  rw [show move (-o) D = box (4*r) from recenter_move ..] at hF
  rw [recenter_sdiff,show move (-o) D = box (4*r) from recenter_move ..] at hG
  change (∫ σ, f' σ * g' σ ∂(free (move (-o) V)).toMeasure) = _ at hP
  change (∫ σ, f' σ ∂(free (box (4*r))).toMeasure) = _ at hF
  change (∫ σ, g' σ ∂(free (move (-o) V \ box (4*r))).toMeasure) = _ at hG
  rw [hP,hF,hG,← mul_assoc] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box
end
