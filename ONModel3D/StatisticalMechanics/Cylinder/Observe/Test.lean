module

public import ONModel3D.StatisticalMechanics.Cylinder.Observe.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Observe.Moving
import Mathlib.Tactic

/-! Transport full-coordinate tests through a convergent sequence of seam transformations. -/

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

variable {L : ℕ → ℕ+} {u : ℕ → GroupO N}
  {y : ∀ n, Square (L n)} {x : Rotor.Field N} {g : H N} {τ : Momentum → ℂ}

theorem variable_test (hβ : 0 ≤ β) (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R)
    (h : Weak N β ρ A r R) (hL : Tendsto L atTop Shape.widths)
    {F : Reading.Full N S →ᵇ ℝ} {f : ℕ → Reading.Full N S →ᵇ ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ n z, ‖f n z - F z‖ ≤ B)
    (hc : ∀ z, Tendsto (fun p : ℕ × Reading.Full N S => f p.1 p.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (F z))) :
    Tendsto (fun n => ∫ z, f n (Reading.Z S A z) *
      (Affinity.U N (L n) β r z * Affinity.U N (L n) β R z) ∂Facing.reference N (L n) β) atTop
      (𝓝 (tail N S r R * ∫ p, F (embed p) * (amplitude ρ r p * amplitude ρ R p)
        ∂Truncation.reference N S)) := by
  let _ := Reading.borel_full N S
  let _ := Reading.borel_space N S
  refine moving (fun n => Reading.measurable_Z N (L n) S A) ?_
    (continuous_embed N S).measurable ?_ (fun g => (h S g).comp hL) hB hbd hc
  · filter_upwards [hL.eventually Shape.even] with n hn
    exact ⟨Hellinger.pair_int
      (Hellinger.unit_mem (Affinity.U _ _ _ _).continuous.measurable
        (Affinity.norm_facing N hβ hn hr))
      (Hellinger.unit_mem (Affinity.U _ _ _ _).continuous.measurable
        (Affinity.norm_facing N hβ hn hR)),
      fun z => (mul_pos (Affinity.U_pos hβ hn hr z) (Affinity.U_pos hβ hn hR z)).le⟩
  · exact Hellinger.pair_int
      (Hellinger.unit_mem (Truncation.continuous_amplitude N S ρ r).measurable
        (Truncation.unit N S hρ hr))
      (Hellinger.unit_mem (Truncation.continuous_amplitude N S ρ R).measurable
        (Truncation.unit N S hρ hR))

theorem test (hβ : 0 ≤ β) (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R)
    (h : Weak N β ρ A r R) (hL : Tendsto L atTop Shape.widths) (hu : Tendsto u atTop (𝓝 g.val))
    (hx : Tendsto (fun n => Real.sqrt (L n).val • ((column (u n)).val - (north N).val))
      atTop (𝓝 (Chart.pack (x,0))))
    (hτ : ∀ k, Tendsto (fun n => Fock.translation (y n) k) atTop (𝓝 (τ k)))
    (f : Space N S →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, f (Reading.φ (u n) (y n) (Reading.Z S A z)) *
      (Affinity.U N (L n) β r z * Affinity.U N (L n) β R z) ∂Facing.reference N (L n) β) atTop
      (𝓝 (tail N S r R * ∫ p, f (Truncation.forward g x τ p) * (amplitude ρ r p * amplitude ρ R p)
        ∂Truncation.reference N S)) := by
  let F := f.compContinuous ⟨_, (Truncation.continuous_forward S g x τ).comp
    (Reading.continuous_proj N S)⟩
  let f' := fun n => f.compContinuous ⟨_, Reading.continuous_φ S (u n) (y n)⟩
  have hb : ∀ n z, ‖f' n z - F z‖ ≤ ‖f‖ + ‖f‖ :=
    fun n z => (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
  have hc : ∀ z, Tendsto (fun p : ℕ × Reading.Full N S => f' p.1 p.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (F z)) := fun z =>
    (f.continuous.tendsto _).comp (Reading.tendsto_φ
      (u := u ∘ Prod.fst) (y := fun p => y p.1) (L := L ∘ Prod.fst)
      (hu.comp tendsto_fst) (hx.comp tendsto_fst) (fun k => (hτ k).comp tendsto_fst) tendsto_snd)
  have ht := variable_test hβ hρ hr hR h hL (by positivity) hb hc
  simpa only [F, f', BoundedContinuousFunction.compContinuous_apply,
    ContinuousMap.coe_mk, Function.comp_apply, proj_embed] using ht

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Observe
end
