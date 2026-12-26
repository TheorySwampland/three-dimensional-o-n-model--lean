module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing.Compact

/-! On a compact domain of nonnegative strengths the angular partition has a positive minimum, including at zero edge strengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open Rotation (turn snapshot rate)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

open Five.Angular (Z F Z_eq)
open Moderate.Exchange (tableGain edgeTable)
open Large.Plane (charge shifted continuous_shifted)

variable {X V E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype V] [Fintype E] {S : Set X} {J : X → E → ℝ}

omit [Fintype V] in
theorem table_smooth (u v : E → V) (hJ : ContDiff ℝ 1 J) (k : E ⊕ V) :
    ContDiff ℝ 1 (fun x => edgeTable u v (J x) 1 k) := by
  cases k with
  | inl e => exact (contDiff_pi.mp hJ e).mul contDiff_const
  | inr i => exact contDiff_const

theorem partition_lipschitz (u v : E → V) (t : E → ℝ)
    (hS : IsCompact S) (hJ : ContDiff ℝ 1 J) :
    ∃ L, LipschitzOnWith L (fun x => Z u v (J x) t 1) S := by
  let b (w : V → Circle) (e : E ⊕ V) := shifted (charge u v e) (Sum.elim t 0 e) w
  have hb : Continuous b := continuous_pi fun e =>
    (continuous_shifted (charge u v e)).comp (continuous_const.prodMk continuous_id)
  let f (p : X × (E ⊕ V → ℂ)) :=
    Complex.exp (∑ e, (edgeTable u v (J p.1) 1 e : ℂ) * p.2 e)
  have hf : ContDiff ℝ 1 f := by
    refine ContDiff.cexp <| ContDiff.sum fun e _ => ContDiff.mul ?_ ?_
    · exact Complex.ofRealCLM.contDiff.comp ((table_smooth u v hJ e).comp contDiff_fst)
    exact (contDiff_apply ℝ (fun _ : E ⊕ V => ℂ) e).comp contDiff_snd
  simp_rw [Z_eq]
  exact average_lipschitz hS hf (PhaseDiagram.XY.product V) hb

theorem free_lipschitz (u v : E → V) (t : E → ℝ)
    (hS : IsCompact S) (hJ : ContDiff ℝ 1 J) (hp : ∀ x ∈ S, 0 ≤ J x) :
    ∃ L, LipschitzOnWith L (fun x => F u v (J x) t 1) S :=
  log_lipschitz hS (partition_lipschitz u v t hS hJ)
    (fun x hx => Arrow.Z_pos u v (hp x hx) t)

theorem table_lipschitz (u v : E → V) (t : E → ℝ)
    (hS : IsCompact S) (hJ : ContDiff ℝ 1 J) (hp : ∀ x ∈ S, 0 ≤ J x) :
    ∃ L, LipschitzOnWith L (fun x => tableGain u v (J x) t 1) S := by
  obtain ⟨A,hA⟩ := free_lipschitz u v t hS hJ hp
  obtain ⟨B,hB⟩ := free_lipschitz u v 0 hS hJ hp
  refine ⟨A+B,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [Arrow.gain_eq _ _ (hp x hx), Arrow.gain_eq _ _ (hp y hy)]
  exact (hA.sub hB).dist_le_mul _ hx _ hy

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing
end
