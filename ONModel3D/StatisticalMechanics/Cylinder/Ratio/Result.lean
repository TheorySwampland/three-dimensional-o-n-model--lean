module

public import ONModel3D.StatisticalMechanics.Cylinder.Ratio.Product
public import ONModel3D.StatisticalMechanics.Cylinder.Ratio.Moment
import Mathlib.Tactic

/-! The nonzero modes contribute a uniformly bounded density-ratio second moment at every finite cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter Mehler Restriction Rotor
open scoped ComplexConjugate
open scoped Topology Matrix NNReal Real

variable {N L : ℕ+} {r R M : ℕ} {S : Finset Label} {τ : Momentum → ℂ}

theorem turn_right_inverse (g : H N) (hn : ∀ x, ‖τ x‖ = 1) (x : Block N S) :
    turn g τ (turn g⁻¹ (fun p => conj (τ p)) x) = x := by
  simpa only [inv_inv, starRingEnd_self_apply] using
    turn_inverse (τ := fun p => conj (τ p)) g⁻¹ (by simp [hn]) x

theorem turn_embedding (S : Finset Label) (g : H N) (hn : ∀ x, ‖τ x‖ = 1) :
    MeasurableEmbedding (turn (S := S) g τ) := by
  let e : Block N S ≃ᵐ Block N S :=
    { toFun := turn g τ
      invFun := turn g⁻¹ (fun x => conj (τ x))
      left_inv := turn_inverse g hn
      right_inv := turn_right_inverse g hn
      measurable_toFun := (turn_preserving S g hn).measurable
      measurable_invFun := (turn_preserving S g⁻¹ (τ := fun p => conj (τ p))
        (by simp [hn])).measurable }
  exact e.measurableEmbedding

theorem borel (N : ℕ+) (S : Finset Label) : BorelSpace (Block N S) := by
  have hb : BorelSpace (Space N) := inferInstance
  have hc : SecondCountableTopology (Space N) := inferInstance
  exact Pi.borelSpace (X := fun _ : ↥S => Space N)

theorem field_measurable (N : ℕ+) (S : Finset Label) (r : ℕ) :
    Measurable (field (N := N) (S := S) r) := by
  have := borel N S
  exact (continuous_field N S r).measurable

theorem field_memLp (N : ℕ+) (S : Finset Label) (hr : 0 < r) :
    MemLp (field r) 2 (reference N S) :=
  (memLp_two_iff_integrable_sq (field_measurable N S r).aestronglyMeasurable).mpr
    (Mehler.integrable_pos (integral_square N S hr) one_pos)

theorem integrable_mixed (N : ℕ+) (S : Finset Label) (hr : 0 < r) (hR : 0 < R) :
    Integrable (fun x => field r x * field R x) (reference N S) :=
  (field_memLp N S hr).integrable_mul (field_memLp N S hR)

theorem integrable_twisted (S : Finset Label) (hr : 0 < r) (g : H N) (hn : ∀ x, ‖τ x‖ = 1) :
    Integrable (fun x => field r x * field r (turn g τ x)) (reference N S) :=
  (field_memLp N S hr).integrable_mul
    ((field_memLp N S hr).comp_measurePreserving (turn_preserving S g hn))

theorem integrable_ratio (N : ℕ+) (S : Finset Label) (hr : 0 < r) (hR : r ≤ R) :
    Integrable (fun x => field r x ^ 4 / field R x ^ 2) (reference N S) := by
  exact Mehler.integrable_pos (integral_ratio N S r R)
    (prod_pos fun k _ => (moment_le N hr hR k).1)

theorem bound (N : ℕ+) (hr : 0 < r) : ∃ C : ℝ, 0 < C ∧
    ∀ R : ℕ, r ≤ R → ∀ S : Finset Label,
      (∫ x, field r x ^ 4 / field R x ^ 2 ∂reference N S) ≤ C := by
  simpa only [integral_ratio] using moment_bound N hr

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio
end
