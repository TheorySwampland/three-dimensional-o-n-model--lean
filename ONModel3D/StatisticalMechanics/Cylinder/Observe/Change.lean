module

public import ONModel3D.StatisticalMechanics.Cylinder.Observe.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.AngularLimit.Atom
import Mathlib.Tactic

/-! Conjugate the two observations by the exact change of variables on each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Observe

open Filter MeasureTheory
open Mehler (Label)
open Restriction (H)
open Direction (column north)
open Truncation (Space amplitude tail shifted)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {S : Finset Label} {β ρ A : ℝ} {r R : ℕ}

variable {L : ℕ+} {g : H N} {x : Rotor.Field N} {τ : Momentum → ℂ}

theorem unit (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r)
    (u : GroupO N) (y : Square L) :
    (∫ z, Affinity.U N L β r (z.1, Copy.combined u y z.2) ^ 2 ∂Facing.reference N L β) = 1 :=
  (Truncation.change _ (Unitary.preserving (Facing.law N L β) β u y)
    (f := fun z => Affinity.U N L β r z ^ 2) ((Affinity.U N L β r).continuous.pow 2)).trans
    (Affinity.norm_facing N hβ hL hr)

theorem physical (hN : 2 ≤ N.val) (β A : ℝ) (r R : ℕ) (u : GroupO N)
    (y : Square L) (f : Space N S →ᵇ ℝ) :
    (∫ z, f (Reading.X S A z) *
      (Affinity.U N L β r (z.1, Copy.combined u y z.2) *
       Affinity.U N L β R (z.1, Copy.combined u y z.2)) ∂Facing.reference N L β) =
    ∫ z, f (Reading.φ u y (Reading.Z S A z)) *
      (Affinity.U N L β r z * Affinity.U N L β R z) ∂Facing.reference N L β := by
  let _ := Reading.borel_space N S
  let F := fun z : Layer N L × Layer N L =>
    f (Reading.X S A (z.1, (Copy.combined u y).symm z.2)) *
      (Affinity.U N L β r z * Affinity.U N L β R z)
  have hm : Measurable F :=
    (f.continuous.measurable.comp ((Reading.measurable_X N L S A).comp
      (measurable_fst.prodMk ((Copy.combined u y).symm.measurable.comp measurable_snd)))).mul
      ((Affinity.U N L β r).continuous.measurable.mul (Affinity.U N L β R).continuous.measurable)
  have hp := Unitary.preserving (Facing.law N L β) β u y
  have he : (∫ z, F (Unitary.act u y z) ∂Facing.reference N L β) =
      ∫ z, F z ∂Facing.reference N L β := by
    rw [← integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable, hp.map_eq]
  refine Eq.trans ?_ (he.trans ?_)
  · simp only [F, Unitary.act_apply, Homeomorph.symm_apply_apply]
  · apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (AngularLimit.mean_ne_zero hN L β)]
      with z hz
    rw [Reading.φ_Z S A u y z.1 hz]

theorem limiting (ρ : ℝ) (r R : ℕ) (g : H N) (x : Rotor.Field N)
    (hn : ∀ k, ‖τ k‖ = 1) (f : Space N S →ᵇ ℝ) :
    (∫ p, f (Truncation.forward g x τ p) * (amplitude ρ r p * amplitude ρ R p)
      ∂Truncation.reference N S) =
    ∫ p, f p * (amplitude ρ r (shifted g x τ p) * amplitude ρ R (shifted g x τ p))
      ∂Truncation.reference N S := by
  let _ := Reading.borel_space N S
  rw [← Truncation.change _ (Truncation.shifted_preserving S g x hn)
    (f := fun p => f (Truncation.forward g x τ p) * (amplitude ρ r p * amplitude ρ R p))
    ((f.continuous.comp (Truncation.continuous_forward S g x τ)).mul
      ((Truncation.continuous_amplitude N S ρ r).mul (Truncation.continuous_amplitude N S ρ R)))]
  simp only [Truncation.forward_shifted g x hn]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Observe
end
