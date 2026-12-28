module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Stable

/-! The finite energy labels give a dense family of exterior tests.
Their initial cost is a fixed heat norm independent of the physical
separation after changing units. -/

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

theorem finite_dense (hh : RegularHeat P) :
    Dense {x : P.E | ∃ L, x ∈ band P.heat L} := by
  have hm : Monotone (band P.heat) := fun _ _ hu => band_mono hu
  have hd : Dense (↑(⨆ e : ℝ, level P.heat e) : Set P.E) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hh.total
  have he : (⨆ e : ℝ, level P.heat e) ≤ ⨆ L : ℝ, band P.heat L :=
    iSup_le fun e => (level_le_band le_rfl).trans (le_iSup (band P.heat) e)
  exact hd.mono fun x hx => (Submodule.mem_iSup_of_directed _ hm.directed_le).mp (he hx)

theorem test_dense (S : Motion P) (hh : RegularHeat P) (ht : 0 < t) :
    Dense (S.terminal (2*t) '' {x : P.E | ∃ L, x ∈ band P.heat L}) :=
  (dense S (by positivity : 0 < 2*t)).dense_image (S.terminal _).continuous (finite_dense hh)

def initial (S : Motion P) (x : P.E) : P.E := S.H (S.L (2:ℝ)⁻¹ (S.H (S.J x)))

theorem test_norm (S : Motion P) (ht : 0 < t) (x : P.E) :
    ‖adjoint (S.terminal t) (S.terminal (2*t) x)‖ = ‖S.initial x‖ := by
  rw [S.pull ht,S.mirror_norm]
  simp only [terminal,ContinuousLinearMap.comp_apply]
  rw [S.product _ (by positivity) _ (by positivity),
    show (2*t)⁻¹*(2*(2*t)) = 2 by field_simp,S.reflect _ (by norm_num),S.twice]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion
