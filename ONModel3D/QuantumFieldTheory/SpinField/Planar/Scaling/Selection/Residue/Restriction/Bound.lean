module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Factor

/-! Boundedness of each coefficient survives composition, differentiation,
projection and substitution of a fixed analytic field at a moving origin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction

open Asymptotics Filter Meet Selection.Path FormalMultilinearSeries
open scoped Topology

variable {σ E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter σ} {p q : σ → FormalMultilinearSeries ℝ E F}

theorem bounded_fixed (p : FormalMultilinearSeries ℝ E F) :
    BoundedCoeff l (fun _ => p) :=
  fun i => isBigO_const_const (p i) one_ne_zero _

theorem bounded_sub (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) :
    BoundedCoeff l (fun s => p s - q s) :=
  fun i => (hp i).sub (hq i)

theorem bounded_linear (hp : BoundedCoeff l p) (L : F →L[ℝ] G) :
    BoundedCoeff l (fun s => L.compFormalMultilinearSeries (p s)) := by
  intro i
  refine (IsBigO.of_norm_le fun s => L.norm_compContinuousMultilinearMap_le
    (p s i)).trans ?_
  exact (hp i).norm_left.const_mul_left _

theorem bounded_derivative (hp : BoundedCoeff l p) :
    BoundedCoeff l (fun s => (p s).derivSeries) := by
  have hc : BoundedCoeff l (fun s => (p s).changeOriginSeries 1) := by
    intro i
    refine IsBigO.fun_sum (A := fun (u : {s : Finset (Fin (1+i)) // s.card = i}) j =>
      (p j).changeOriginSeriesTerm 1 i u u.property) ?_
    intro u _
    refine (IsBigO.of_norm_le fun s =>
      ((p s).norm_changeOriginSeriesTerm 1 i u u.property).le).trans ?_
    exact (hp (1+i)).norm_left
  exact bounded_linear hc (continuousMultilinearCurryFin1 ℝ E F :
    (E [×1]→L[ℝ] F) →L[ℝ] E →L[ℝ] F)

theorem bounded_substitute [CompleteSpace G] {W : F → G}
    {b : FormalMultilinearSeries ℝ F G} {z : F} (hb : HasFPowerSeriesAt W b z)
    (hp : BoundedCoeff l p) (ht : Tendsto (fun s => origin (p s)) l (𝓝 z)) :
    BoundedCoeff l (fun s => substitute b z (p s)) := by
  obtain ⟨r, hr⟩ := hb
  exact bounded_comp (centered_bounded hp) (moving_expansion hr ht).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction
