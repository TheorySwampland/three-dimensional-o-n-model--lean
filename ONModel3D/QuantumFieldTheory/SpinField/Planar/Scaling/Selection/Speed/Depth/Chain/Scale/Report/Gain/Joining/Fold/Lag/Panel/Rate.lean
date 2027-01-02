module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Column
import Mathlib.Tactic.Ring

/-! Carry small scalar errors through the full derivative without charging for a second copy of the volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Finset Filter Module WordJet PowerSeries
open scoped Classical

variable {I X : Type} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {x y : X} {n : ℕ} {E : ℝ}
    (b : Basis I ℝ X) (T : FormalMultilinearSeries ℝ X X)

theorem difference_scaled {v : ℝ} (hv : 0 < v) (hE : 0 ≤ E)
    {f g : I → X → Direction}
    (hf : ∀ a i, i ≤ n → ∀ z, ‖z‖ ≤ 1 → |v * (coeff i (f a z) - coeff i (g a z))| ≤ E)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |v * (coeff n (pull b T f x y) - coeff n (pull b T g x y))| ≤ pullPrice b T n * E := by
  rw [abs_mul,abs_of_pos hv,mul_comm,← le_div_iff₀ hv,mul_div_assoc]
  apply pull_difference b T (div_nonneg hE hv.le) _ hx hy
  intro a i hi z hz
  have h := hf a i hi z hz
  rwa [abs_mul,abs_of_pos hv,mul_comm,← le_div_iff₀ hv] at h

open Meet.Trajectory (layer)
open Meet.Resolvent (Sequence)

variable {l : Filter ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (Y →L[ℝ] ℝ)))}

theorem actual_price (h : Meet.Trajectory.Growth l (fun s => layer (R s))) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ j : ℕ,
      pullPrice b (Actual.Window.direction R (fun _ => -(j:ℤ)) s) n ≤ C * Real.exp (ε*j) := by
  let L := ContinuousLinearMap.fst ℝ X (Y →L[ℝ] ℝ)
  let Z := fun s i => L.compFormalMultilinearSeries (layer (R s) i)
  have hz : Meet.Trajectory.Growth l Z := by
    intro k
    exact ((Meet.Trajectory.Mild.const l ‖L‖).mul (h k).norm).mono
      (.of_forall fun s i => L.norm_compContinuousMultilinearMap_le (layer (R s) i k))
  obtain ⟨C,hC,hp⟩ := price_mild b hz n ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hp] with s hs j
  have hh := (Real.le_norm_self _).trans (hs (-(j:ℤ)))
  simpa only [Meet.Green.discount,Int.natAbs_neg,Int.natAbs_natCast] using! hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
