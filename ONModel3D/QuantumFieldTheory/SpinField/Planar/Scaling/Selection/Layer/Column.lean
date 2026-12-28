module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Layer.Data
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Secant

/-! The true first derivative of the stationary table controls the
moving columns. The correction has zero limit in degrees zero and
one because the letter drift is flat through degree one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer

open Filter Module Asymptotics Meet Selection.Path Selection.Path.Series
open Residue (ReferenceData Observations)
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X E V U H : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
    {h : X → H} {l : Filter ℕ} {x : ℕ → E} {w ε : ℕ → ℝ}
    {Λ : Type*} {read : Λ → X} {channel : Λ → Λ}
    {raw Q : Family ℕ X V} {u : Family ℕ X X}

theorem column_limit (ho : Observations l b F w h S.Z read channel raw u)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hZ : AnalyticAt ℝ S.Z 0) (hw : Tendsto w l (𝓝 0))
    (hc : Multiple l w (Q - raw) u) :
    Tendsto (fun s => origin (S.column Q s).derivSeries) l (𝓝 S.jacobian) := by
  apply Series.operator_limit
  intro v
  obtain ⟨a,ha,hr⟩ := (ho.finite.first hz hd hZ v).2
  rw [Residue.first_coefficient hZ v ha] at hr
  have ht := (Residue.correction_vanishes hc hw v (ho.drift.flat hz hd v)).add hr
  simp only [Pi.sub_apply, FormalMultilinearSeries.sub_apply, _root_.sub_apply,
    sub_add_cancel, zero_add] at ht
  refine ((S.detector.continuous.tendsto _).comp ht).congr fun s => ?_
  rw [origin_deriv]
  rfl

theorem column (ho : Observations l b F w h S.Z read channel raw u)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hZ : AnalyticAt ℝ S.Z 0) (hw : Tendsto w l (𝓝 0))
    (hc : Multiple l w (Q - raw) u) (hJ : Function.Injective S.jacobian) :
    LowerBound l (S.column Q) := by
  obtain ⟨K,hK,h⟩ := S.jacobian.injective_iff_antilipschitz.mp hJ
  let J : Family ℕ X (X →L[ℝ] E) := fun _ => constFormalMultilinearSeries ℝ X S.jacobian
  have hi : Nondegenerate l J := by
    refine ⟨K,hK,Eventually.of_forall fun _ v => ?_⟩
    exact ZeroHomClass.bound_of_antilipschitz S.jacobian h v
  have he := column_limit ho hz hd hZ hw hc
  have ht : Tendsto (fun s => origin (J s) - origin (S.column Q s).derivSeries) l (𝓝 0) := by
    simpa only [sub_self] using! (tendsto_const_nhds (x := S.jacobian)).sub he
  obtain ⟨C,hC,hb⟩ := hi.of_limit (B := fun s => (S.column Q s).derivSeries) ht
  exact ⟨C,hC,by simpa only [origin_deriv] using hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer
end
