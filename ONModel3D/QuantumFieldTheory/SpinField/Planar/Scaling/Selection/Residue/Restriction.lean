module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Test

/-! Derive all differentiated arc tests from the actual-layer equations.
The only arc limits imposed on the input are for the undifferentiated
raw table and the letter drift. The former is read one order less far
than the latter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction

open Filter Meet Selection.Path FormalMultilinearSeries
open scoped Topology

variable {σ X E V U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  {l : Filter σ} {w : σ → ℝ} {Z : X → V} {f : X → X} {W : V → E →L[ℝ] U} {D : V → E →L[ℝ] E}
  {raw : σ → FormalMultilinearSeries ℝ X V} {u : σ → FormalMultilinearSeries ℝ X X}
  {φ : σ → FormalMultilinearSeries ℝ X E} {Y : σ → FormalMultilinearSeries ℝ E V}
  {g : σ → FormalMultilinearSeries ℝ E E} {P : U →L[ℝ] E} {L : V →L[ℝ] U}
  {A : σ → FormalMultilinearSeries ℝ X (X →L[ℝ] E)} {J : X →L[ℝ] E}
  {p : FormalMultilinearSeries ℝ V (E →L[ℝ] U)}
  {d : FormalMultilinearSeries ℝ V (E →L[ℝ] E)}

theorem Limits.test (hl : Limits l Z f raw u) (hZ : AnalyticAt ℝ Z 0)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ s in l, 0 ≤ w s)
    (c : Coordinates l w (P.comp L) raw u φ Y g) (hr : BoundedCoeff l raw)
    (hA : Factor l w (fun s => (g s).comp (φ s)) u A)
    (hs : Tendsto (fun s => origin (A s)) l (𝓝 J))
    (hy : Tendsto (fun s => origin (Y s)) l (𝓝 (Z 0)))
    (hW : HasFPowerSeriesAt W p (Z 0)) (hD : HasFPowerSeriesAt D d (Z 0))
    (hd : D (Z 0) = 0)
    (he : Multiple l w (fun s => (L.compFormalMultilinearSeries (Y s)).derivSeries -
      substitute p (Z 0) (Y s)) g)
    (he' : Multiple l w (fun s => (g s).derivSeries - substitute d (Z 0) (Y s)) g) :
    ArcTest l P J (L ∘ Z) f (W ∘ Z) (D ∘ Z) := by
  intro a ha ha₀ B hB m hm hm'
  obtain ⟨q, hq⟩ := ha
  obtain ⟨hu, t, ht, hr'⟩ := hl a q hq ha₀ B.f hB.force m hm hm'
  have hq₀ : q 0 = 0 := by
    ext
    rw [hq.coeff_zero, ha₀]
    rfl
  let v := fun s => (φ s).comp q
  have hv₀ (s : σ) : v s 0 = 0 := by
    ext
    simp only [v, comp_coeff_zero', c.center, _root_.zero_apply]
  have hv : BoundedCoeff l v := bounded_comp (bounded_fixed q) c.column
  have hY := table_limit c hr hw hn hq₀ hu hm hr'
  have hx : AnalyticAt ℝ (Z ∘ a) 0 := hZ.comp_of_eq hq.analyticAt ha₀
  have hx₀ : (Z ∘ a) 0 = Z 0 := congrArg Z ha₀
  have ht' : B.Y = L ∘ t := hB.table.unique (ht.map L) .rfl
  refine contact hw hn hv hv₀ (bounded_linear c.table L) c.drift
    (bounded_substitute hW c.table hy) (bounded_substitute hD c.table hy)
    he he' ?_ (secant hA.bounded hs q m) ?_ hu ?_ ?_ ?_ hm ?_
  · intro s
    rw [show euler (v s).coeff = _ from projected c hq₀ s]
    funext i
    simp only [pull, v, euler, linear_coeff, Function.comp_apply, ContinuousLinearMap.comp_apply,
      map_nsmul]
  · intro i _
    simpa only [pull, v, comp_assoc] using pull_factor hA hw hn (bounded_fixed q)
      (fun _ => hq₀) (bounded_comp c.column c.drift) c.letter i
  · intro i hi
    simp only [ht', Function.comp_apply, pull, linear_coeff]
    exact (L.continuous.tendsto _).comp (hY _ hi)
  · exact fun _ hi => field hW hy hx hx₀ ht hB.response (fun _ hj => hY _ (hj.trans_lt hi))
  · exact fun _ hi => field hD hy hx hx₀ ht hB.feedback (fun _ hj => hY _ (hj.trans_lt hi))
  have h₀ := constant (hD.analyticAt.comp_of_eq hx hx₀) hB.feedback
  simpa only [Function.comp_apply, ha₀, hd] using h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction
