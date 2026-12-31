module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Right
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Menu

/-! Normalize the graph and the letter reading with exactly
the same finite-dimensional section. No uniform estimate on
the letter coefficients is needed at this stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

variable {U V E ι : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι}

open Recovery.Letter (Word)

structure Reading (A : Type) (m r : ℕ) (V E : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  graph : V →L[ℝ] E
  probe : Word A m → V →L[ℝ] ℝ
  inside : ∀ w v, (∀ i : ↥(box m), i.val ∈ box (m-r) → w i = v i) → probe w = probe v

variable {A : Type} {m r : ℕ} {Q : E →L[ℝ] U}
    (y : Reading A m r V E) (W : U →L[ℝ] V)

def Reading.normalized (h : ∀ x, Q (y.graph (W x)) = x) :
    Calibration.Gap.Menu A m r Q where
  J := y.graph.comp W
  probe w := (y.probe w).comp W
  right := h
  inner w v he := by rw [y.inside w v he]

theorem Reading.exact [Fintype A] (h : ∀ x, Q (y.graph (W x)) = x)
    (f : Word A m → ℝ) (O : E →L[ℝ] ℝ)
    (he : ∀ x, ∑ w, f w * y.probe w x = O (y.graph x)) (x : U) :
    ∑ w, f w * (y.normalized W h).probe w x = O ((y.normalized W h).J x) := he (W x)

theorem normalize [FiniteDimensional ℝ U] {j t : ι → ℕ} {P : V →L[ℝ] U}
    (y : ∀ i, Reading A (j i) (t i) V E) (hp : Function.Surjective P)
    (ht : ∀ x, Tendsto (fun i => Q ((y i).graph x)) l (𝓝 (P x)))
    {D : ℝ} (hD : 0 ≤ D) (hb : ∀ᶠ i in l, ‖(y i).graph‖ ≤ D) :
    ∃ C > (0:ℝ), ∀ᶠ i in l, ∃ W : U →L[ℝ] V,
      ∃ h : ∀ x, Q ((y i).graph (W x)) = x,
        ‖W‖ ≤ C ∧ ‖((y i).normalized W h).J‖ ≤ D*C := by
  obtain ⟨C,hC,he⟩ := right (P := fun i => Q.comp (y i).graph) hp ht
  refine ⟨C,hC,?_⟩
  filter_upwards [he,hb] with i hi hi'
  obtain ⟨W,hW,h⟩ := hi
  exact ⟨W,h,hW,((y i).graph.opNorm_comp_le W).trans
    (mul_le_mul hi' hW (norm_nonneg _) hD)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
