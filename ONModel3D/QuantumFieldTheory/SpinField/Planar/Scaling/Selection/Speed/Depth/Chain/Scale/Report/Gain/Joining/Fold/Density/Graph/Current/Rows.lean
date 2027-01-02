module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Sample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Period

/-! Recover the middle row of the same measured implicit equation as the period defect. This identifies the column before applying its fixed projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {X V G K Q S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [CompleteSpace G] [CompleteSpace K]
    {l : Filter ℕ} {w : ℕ → ℝ} {p : Family ℕ X V} {u : Family ℕ X X} {o : V}
    {A : Family ℕ X (S →L[ℝ] G →L[ℝ] K)}
    {T : Family ℕ X (G →L[ℝ] K)} {L : Family ℕ X (G →L[ℝ] G)} {P : Family ℕ X Q}
    {U : V → S →L[ℝ] G →L[ℝ] K} {C : G →L[ℝ] K} {J : K →L[ℝ] G}
    {sp : (G →L[ℝ] K) →L[ℝ] Q →L[ℝ] S} {g : (G →L[ℝ] G) → Q}
    {e : Chart.Equation o G (Rows S G K) (Rows S G K)}
    {a : FormalMultilinearSeries ℝ V (G →L[ℝ] K)}

private theorem middle {A D B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace A] [CompleteSpace D] [CompleteSpace B]
    {y : Family ℕ X A} {z : Family ℕ X D} {b : Family ℕ X B}
    {F : V → A × D × B} {h : FormalMultilinearSeries ℝ V (A × D × B)}
    {q : FormalMultilinearSeries ℝ V D}
    (hF : HasFPowerSeriesAt F h o)
    (hD : HasFPowerSeriesAt (fun t => (F t).2.1) q o)
    (hp : BoundedCoeff l p) (ho : Tendsto (fun n => origin (p n)) l (𝓝 o))
    (hw : PositiveScale l w)
    (hY : Modulo l w u (join y (join z b)) (atTable h o p)) :
    Modulo l w u z (atTable q o p) := by
  let j : A × D × B →L[ℝ] D :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have h₁ : HasFPowerSeriesAt (j ∘ F) q o := hD
  have h₂ := Move.read_solution j hF h₁ hp ho hw hY
  have hj : Move.read j (join y (join z b)) = z := by
    funext s n
    ext1 x
    rfl
  rwa [hj] at h₂

theorem normalized (hw : PositiveScale l w) (hu : (fun n => origin (u n)) =O[l] w)
    (hp : BoundedCoeff l p) (ho : Tendsto (fun n => origin (p n)) l (𝓝 o))
    (hb : e.base = (U o,C,0))
    (hs : ∀ y, e.map y = (y.1,y.2.1 - y.1 (sp y.2.1 (g y.2.2)),J.comp y.2.1))
    (hd : ∀ᶠ x in 𝓝 o, e.rhs x = (U x,0,1))
    (hU : ContinuousAt U o) (hA : Evaluates l w p U A)
    (hT : BoundedCoeff l T) (hT₀ : Tendsto (fun n => origin (T n)) l (𝓝 C))
    (hL : BoundedCoeff l L) (hL₀ : Tendsto (fun n => origin (L n)) l (𝓝 0))
    (hP : Evaluates l w L g P)
    (hn : Modulo l w u (fixed X J ⋄ T) (Series.identity ℕ X G))
    (hr : Modulo l w u T (Magnetic.Word.column_update sp A T P))
    (ha : HasFPowerSeriesAt (fun z => (e.solution z).2.1) a o) :
    Modulo l w u T (atTable a o p) := by
  have hY := join_bound hA.bounded (join_bound hT hL)
  have hi : Tendsto (fun n => origin (join A (join T L) n)) l (𝓝 e.base) := by
    rw [hb]
    exact (hA.limit ho hw.zero hU).prodMk_nhds (hT₀.prodMk_nhds hL₀)
  have hz : Evaluates l w p (fun _ => (0 : G →L[ℝ] K)) 0 := by
    have h := Evaluates.constant (l := l) (a := w) (p := p) (0 : G →L[ℝ] K)
    simpa only [sub_self] using eval_sub h h
  have he : Evaluates l w p (fun _ => (1 : G →L[ℝ] G)) (Series.identity ℕ X G) :=
    Evaluates.constant (ContinuousLinearMap.id ℝ G)
  have hm : Modulo l w u (T - Magnetic.Word.column_update sp A T P) 0 := by
    simpa only [sub_self] using hr.sub (Modulo.refl u (Magnetic.Word.column_update sp A T P))
  have h₁ := eval_system hw.zero hs hA.bounded hT hL hP
  have h₂ := eval_congr hw.zero hp ho (eval_join hA (eval_join hz he)) (EventuallyEq.symm hd)
  have h₃ := join_modulo hw (Modulo.refl u A) (join_modulo hw hm hn)
  obtain ⟨z,hz'⟩ := e.analytic
  have h₄ := Move.solve e.system e.regular e.data e.analytic e.at_base e.satisfies
    hY hp hi ho hw hu h₁ h₂ h₃ hz'
  exact middle (A := S →L[ℝ] G →L[ℝ] K) (D := G →L[ℝ] K) (B := G →L[ℝ] G)
    (F := e.solution) (y := A) (z := T) (b := L) hz' ha hp ho hw h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current
end
