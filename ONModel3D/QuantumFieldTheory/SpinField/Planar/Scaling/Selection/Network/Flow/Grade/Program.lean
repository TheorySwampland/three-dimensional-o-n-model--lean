module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Change

/-! A cut program consists of finitely many scalar products and sums. Its slots may be realized independently of one another. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Filter Mark
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Germ (formal formal_mul formal_sum)
open scoped Topology Ring Classical

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {F : Frame κ}

variable {L : Mark.Space (MvPowerSeries ι ℝ) →ₗ[MvPowerSeries ι ℝ] (MvPowerSeries ι ℝ)} {U : (ι → ℝ) → Mark.Space ℝ →ₗ[ℝ] ℝ}
variable {D : Module.End (MvPowerSeries ι ℝ) (κ → (MvPowerSeries ι ℝ))}

open Speed.Depth.Radial.Magnetic.Word.Cut (Program Slot)

variable {α σ : Type} {f : Slot α σ → (MvPowerSeries ι ℝ)} {g : (ι → ℝ) → Slot α σ → ℝ}

theorem program (P : Program α σ)
    (h : ∀ i, Realizes Z (f i) (fun z => g z i)) :
    Realizes Z (P.finish (algebraMap ℝ (MvPowerSeries ι ℝ)) f)
      (fun z => P.finish (algebraMap ℝ ℝ) (g z)) := by
  simp only [Program.finish_eq_sum]
  exact Realizes.sum fun i => (Realizes.constant _ _).mul
    (Realizes.prod (fun j => h (P.item i j)) Finset.univ)

omit [DecidableEq ι] in
theorem program_analytic (P : Program α σ) {z : (ι → ℝ)} (h : ∀ i, AnalyticAt ℝ (fun y => g y i) z) :
    AnalyticAt ℝ (fun y => P.finish (algebraMap ℝ ℝ) (g y)) z := by
  simp only [Program.finish_eq_sum]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => h (P.item i j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
