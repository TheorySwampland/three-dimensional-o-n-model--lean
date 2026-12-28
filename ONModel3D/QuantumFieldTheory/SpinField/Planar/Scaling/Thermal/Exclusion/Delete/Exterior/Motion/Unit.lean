module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Pair

/-! Identify the unit translation through its values on the heat
levels. Compactness supplies all finite energy approximations needed
to extend the lattice computation to the full physical plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber level band level_le_band band_mono)
open Detection.Mixing (Advances RegularHeat multiplier)
open Detection.Positive.Cross (Frame transition_stable)
open Detection.Positive.Cross.Ratio (dense)
open ContinuousLinearMap (adjoint)

variable {ι : Type*} {l : Filter ι} {N p q : ι → ℕ} {P : Fiber}
    [CompleteSpace P.E] {C : Frame P l} {t : ℝ} {x y : P.E} {S : Motion P}

/-- The unit step of the translation heat agrees with doubling the
distance in the unit terminal state. -/
def UnitStep (S : Motion P) : Prop :=
  ∀ e, ∀ x ∈ level P.heat e, S.H (S.terminal 1 x) = S.terminal 2 (multiplier 1 e • x)

theorem Plates.step (h : Plates C S N) (hn : Tendsto N l atTop)
    (hh : RegularHeat P) (hu : S.UnitStep) (x : P.E)
    (hp : Tendsto (fun i => (p i:ℝ)/N i) l (𝓝 1)) : Advances C C p x (S.H x) := by
  obtain ⟨v,hv,hx⟩ := mem_closure_iff_seq_limit.mp (dense S one_pos x)
  refine Advances.of_limit hx ((S.H.continuous.tendsto _).comp hx) fun n => ?_
  obtain ⟨y,hy⟩ := hv n
  obtain ⟨z,hz⟩ := hh.resolve y
  have he : HasSum z.mode (z.state 0) := by
    simpa only [multiplier,pow_zero,Real.one_rpow,one_smul] using z.expansion 0
  rw [Function.comp_apply,← hy,← hz]
  have hs := (S.terminal 1).hasSum he
  refine Advances.of_limit hs (S.H.hasSum hs) (Advances.sum fun e => ?_)
  rw [hu _ _ (z.eigen e)]
  simpa only [mul_one] using h.double hn _ one_pos _ hp _ _ (z.eigen e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion
