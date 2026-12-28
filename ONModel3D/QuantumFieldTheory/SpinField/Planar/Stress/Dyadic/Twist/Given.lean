module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Lattice
import Mathlib.Tactic.Linarith

/-!
# Comparison of a uniform pin conditioned on an arbitrary exterior

The maximum is attained at the completely aligned configuration.
Rotation invariance removes the common phase from the marginal.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

theorem PinBound.givenConst {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {u v : E → V} {J : E → ℝ} {S T : Finset V} {C : ℝ}
    (h : PinBound (graphWeight u v J) S T C)
    (hd : Disjoint S T) (hJ : 0 ≤ J) (hC : 0 ≤ C) (t : Circle) (z : V → Circle) :
    given S T (graphWeight u v J) (fun _ => t) z ≤
      C * marginal S (graphWeight u v J) (fun _ => t) := by
  refine le_trans (b := given S T (graphWeight u v J) 1 1) ?_ ?_
  · rw [graphWeight_eq]
    exact given_max hd _ hJ _ _
  have hc := continuous_graphWeight u v J
  have hp := graphWeight_pos u v J
  rw [given, joint_one, marginal, pinned_graph_const, ← mul_div_assoc,
    div_le_div_iff₀ (pinned_pos T hc hp 1) (total_pos hc hp), mul_comm _ (∫ z, _ ∂_),
    mul_assoc]
  exact h.aligned hd hJ hC

private theorem region_image_val {Λ : Finset Site} (S : Finset ↥Λ) :
    region Λ (S.image Subtype.val) = S := by
  ext x
  simp only [mem_region, Finset.mem_image, Subtype.val_inj, exists_eq_right]

theorem exteriorPin_of_uniform {C : ℝ}
    (h : ∀ R : ℕ, 1 ≤ R → ∀ c : Site, ∀ Λ S T : Finset Site,
      (∀ x ∈ S, ‖x - c‖ ≤ (2 : ℝ) * R) →
      (∀ x ∈ T, (10 : ℝ) * R ≤ ‖x - c‖) → Angle.UniformCross Λ S T C) :
    ExteriorPin (Real.exp (2 * C)) := by
  intro R hR c Λ S T hS hT b hb hb' t z
  have hs (x : Site) (hx : x ∈ S.image Subtype.val) : ‖x - c‖ ≤ (2 : ℝ) * R := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hS y hy
  have ht (x : Site) (hx : x ∈ T.image Subtype.val) : (10 : ℝ) * R ≤ ‖x - c‖ := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hT y hy
  have hd : Disjoint (S.image Subtype.val) (T.image Subtype.val) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith only [hs x hx, ht x hy, hr]
  have hp := (h R hR c Λ _ _ hs ht).pinBound_le hd hb hb'
  have hc := hp.givenConst (region_disjoint hd) (fun _ => hb) (Real.exp_pos _).le t z
  rw [region_image_val, region_image_val, Angle.freeGraph_eq Λ hb] at hc
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate
end
