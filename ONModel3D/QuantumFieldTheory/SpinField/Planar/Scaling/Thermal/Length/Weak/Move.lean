module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Ghost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Identify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Volume

/-! Shift a pinned observation and enlarge the volume and pin set.
When another block is already identified, pinning its root can only
increase the reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Filter NonGaussian NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Ring.Patch (oneRoot fixed tendsto_magnet)
open Thermal.Ring (identify)

variable {V W E D : Type} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W] [Fintype E] [Fintype D] (g : Bridge.Graph V E)

private def lift (ι : V ↪ W) : Option V ↪ Option W where
  toFun := Option.map ι
  inj' := by
    rintro (_|x) (_|y) h <;> simp_all

theorem fixed_embedding (G : Bridge.Graph W D) (ι : V ↪ W) (κ : E ↪ D)
    (hl : ∀ e, G.left (κ e) = ι (g.left e)) (hr : ∀ e, G.right (κ e) = ι (g.right e))
    (hJ : ∀ e, g.coupling e ≤ G.coupling (κ e)) {S : Finset V} {T : Finset W}
    (hs : ∀ i ∈ S, ι i ∈ T) (x : V) :
    fixed g x S ≤ fixed G (ι x) T := by
  refine le_of_tendsto_of_tendsto (tendsto_magnet g x S) (tendsto_magnet G (ι x) T) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [← response_ghost _ _ ht, ← response_ghost _ _ ht, response_one, response_one]
  refine Ring.Patch.dipole_mono _ _ (lift ι) (κ.sumMap ι) ?_ ?_ ?_ (some x) none
  · rintro (e|i)
    · exact congrArg some (hl e)
    · rfl
  · rintro (e|i)
    · exact congrArg some (hr e)
    · rfl
  · rintro (e|i)
    · exact hJ e
    · change Ring.Patch.field S t i ≤ Ring.Patch.field T t (ι i)
      by_cases h : i ∈ S
      · rw [Ring.Patch.field, Ring.Patch.field, ite_eq_left h, ite_eq_left (hs i h)]
      rw [Ring.Patch.field, ite_eq_right h]
      exact ite_nonneg ht le_rfl

theorem fixed_merged (A S : Finset V) (x : V) :
    fixed (identify g (oneRoot A)) (oneRoot A x) (S.image some) ≤ fixed g x (S ∪ A) := by
  let π := oneRoot (S.image some) ∘ oneRoot A
  let ρ : Option (Option V) → Option V := fun y => y.elim none id
  have he : ρ ∘ π = oneRoot (S ∪ A) := by
    funext i
    by_cases h : i ∈ A <;> by_cases h' : i ∈ S <;> simp [ρ,π,oneRoot,h,h']
  rw [← response_eq_fixed, ← response_eq_fixed]
  have hh := Ring.Lattice.Certificate.fourier_identify (identify g π) ρ (π x) none 1
  rw [pow_one, pow_one] at hh
  rw [response_one,response_one, ← he]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
