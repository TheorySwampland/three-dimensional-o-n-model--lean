module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Allocation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Derivative

/-! At the base parameter terms involving at least two
activated inputs have quadratic size. Only the selected
letter column remains in the source derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

variable {U V E ι : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι}


open Finset
open Recovery.Letter (Word)
variable {A : Type} [Fintype A] {m r : ℕ} (y : Reading A m r V E)

theorem partial_eq {f : ℝ → V → E} {D : ℝ × V →L[ℝ] E} {G : V →L[ℝ] E}
    (hf : HasStrictFDerivAt (Function.uncurry f) D 0) (hz : f 0 0 = 0)
    {C : ℝ} (hc : ∀ᶠ x in 𝓝 (0:V), ‖f 0 x - G x‖ ≤ C*‖x‖*‖x‖) :
    ∀ x, D (0,x) = G x := by
  let I := ContinuousLinearMap.inr ℝ ℝ V
  have ht : HasFDerivAt (f 0) (D.comp I) 0 :=
    hf.hasFDerivAt.comp_continuousLinearMap_of_eq I (map_zero _)
  have he : HasFDerivAt (f 0) G 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
    intro ε hε
    have hu := (continuous_norm.tendsto (0:V)).const_mul C
    rw [norm_zero,mul_zero] at hu
    filter_upwards [hc,hu.eventually_le_const hε] with x hh hx
    rw [zero_add,hz,sub_zero]
    exact hh.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  exact fun x => DFunLike.congr_fun (ht.unique he) x

theorem Reading.first {f : ℝ → V → E} {D : ℝ × V →L[ℝ] E}
    {p : A → ℝ} {K : Word A m → A → ℝ} {F : Word A m → E}
    (hp : ∑ c, p c = 1) (hK : ∀ w, ∑ c, K w c = 1)
    (hf : HasStrictFDerivAt (Function.uncurry f) D 0) (hz : f 0 0 = 0)
    {C : ℝ} (hc : ∀ᶠ x in 𝓝 (0:V), ‖f 0 x - ∑ c, y.allocate p K F y.graph c x‖ ≤
      C*‖x‖*‖x‖) :
    ∀ x, D (0,x) = y.graph x := by
  simp only [y.erased p K F hp hK] at hc
  exact partial_eq hf hz hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
