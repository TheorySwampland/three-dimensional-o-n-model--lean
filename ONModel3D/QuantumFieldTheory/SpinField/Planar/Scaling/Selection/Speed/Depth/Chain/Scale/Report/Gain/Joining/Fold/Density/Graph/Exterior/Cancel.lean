module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Inject
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Solve

/-! Perturb the reference left inverse on the synchronized subspace, and cancel the entire measured equation in the quotient by the moving direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Meet Network Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology _root_.Ring

variable {X E V H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {p : Family ℕ X H} {o : H} {S : E →L[ℝ] E} {P : H → E →L[ℝ] V}
    {A : Family ℕ X (E →L[ℝ] V)} {Y Z : Family ℕ X E}

set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 1024

theorem left_near (hP : AnalyticAt ℝ P o) (hS : S.comp S = S)
    (hs : ∀ᶠ z in 𝓝 o, (P z).comp S = P z)
    (hl : ∃ L : V →L[ℝ] E, L.comp (P o) = S) :
    ∃ Q : H → V →L[ℝ] E, AnalyticAt ℝ Q o ∧ ∀ᶠ z in 𝓝 o, (Q z).comp (P z) = S := by
  obtain ⟨L,hL⟩ := hl
  let K := fun z => 1 - S + L.comp (P z)
  have ha : AnalyticAt ℝ K o :=
    analyticAt_const.add (Chart.analytic_comp analyticAt_const hP)
  have hu : IsUnit (K o) := by
    rw [show K o = 1 by unfold K; rw [hL,sub_add_cancel]]
    exact isUnit_one
  refine ⟨fun z => (K z)⁻¹ʳ.comp L,
    Chart.analytic_comp (Boundary.analytic_inverse ha hu) analyticAt_const,?_⟩
  filter_upwards [Boundary.unit_near ha hu,hs] with z hz h
  have hk : (K z).comp S = L.comp (P z) := by
    refine ContinuousLinearMap.ext fun x => ?_
    change S x - S (S x) + L (P z (S x)) = L (P z x)
    rw [show S (S x) = S x from DFunLike.congr_fun hS x,
      show P z (S x) = P z x from DFunLike.congr_fun h x,sub_self,zero_add]
  rw [ContinuousLinearMap.comp_assoc,← hk,← ContinuousLinearMap.comp_assoc]
  change ((K z)⁻¹ʳ * K z).comp S = _
  rw [_root_.Ring.inverse_mul_cancel _ hz]
  rfl

theorem recover_series (hw : PositiveScale l w) (hp : BoundedCoeff l p)
    (ho : Tendsto (fun i => origin (p i)) l (𝓝 o))
    (hP : AnalyticAt ℝ P o) (hS : S.comp S = S)
    (hs : ∀ᶠ z in 𝓝 o, (P z).comp S = P z)
    (hl : ∃ L : V →L[ℝ] E, L.comp (P o) = S)
    (ha : Evaluates l w p P A) :
    ∃ B : Family ℕ X (V →L[ℝ] E), BoundedCoeff l B ∧
      ∀ Y : Family ℕ X E, BoundedCoeff l Y →
        Close l w (Series.apply B (Series.apply A Y)) (Move.read S Y) := by
  obtain ⟨Q,⟨q,hq⟩,he⟩ := left_near hP hS hs hl
  have hB := Evaluates.field hq hp ho hw.zero
  have hc := (hB.compose ha hw.zero).close (Evaluates.constant S) hp ho hw he
  refine ⟨_,hB.bounded,fun Y hY => ?_⟩
  exact (chain_apply _ A Y).symm.trans
    ((hc.left (ContinuousLinearMap.id ℝ _) hY).trans (fixed_action S Y))

theorem cancel (hw : PositiveScale l w) (hp : BoundedCoeff l p)
    (ho : Tendsto (fun i => origin (p i)) l (𝓝 o))
    (hP : AnalyticAt ℝ P o) (hS : S.comp S = S)
    (hs : ∀ᶠ z in 𝓝 o, (P z).comp S = P z)
    (hl : ∃ L : V →L[ℝ] E, L.comp (P o) = S)
    (ha : Evaluates l w p P A) (hy : BoundedCoeff l Y) (hz : BoundedCoeff l Z)
    (he : Modulo l w v (Series.apply A Y) (Series.apply A Z)) :
    Modulo l w v (Move.read S Y) (Move.read S Z) := by
  obtain ⟨B,hb,h⟩ := recover_series hw hp ho hP hS hs hl ha
  exact ((h Y hy).symm.modulo v).trans
    ((he.right (ContinuousLinearMap.id ℝ (V →L[ℝ] E)) hb).trans ((h Z hz).modulo v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
