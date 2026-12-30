module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Row

/-! Put the renewal identity, normalization and complete one-period
insertion into the analytic equation tested on a lattice visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology

variable {X V G K Q S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup S] [NormedSpace ℝ S]
    {l : Filter ℕ} {w : ℕ → ℝ} {p : Family ℕ X V} {u : Family ℕ X X} {o : V}
    {R : Family ℕ X (X →L[ℝ] G)} {A : Family ℕ X (S →L[ℝ] G →L[ℝ] K)}
    {T : Family ℕ X (G →L[ℝ] K)} {L : Family ℕ X (G →L[ℝ] G)} {P : Family ℕ X Q}

abbrev Rows (S G K : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K] :=
  (S →L[ℝ] G →L[ℝ] K) × (G →L[ℝ] K) × (G →L[ℝ] G)

def column_update (sp : (G →L[ℝ] K) →L[ℝ] Q →L[ℝ] S)
    (A : Family ℕ X (S →L[ℝ] G →L[ℝ] K)) (T : Family ℕ X (G →L[ℝ] K))
    (P : Family ℕ X Q) : Family ℕ X (G →L[ℝ] K) :=
  Series.apply A (Series.apply (Move.read sp T) P)

variable {U : V → S →L[ℝ] G →L[ℝ] K} {C : G →L[ℝ] K} {J : K →L[ℝ] G}
    {sp : (G →L[ℝ] K) →L[ℝ] Q →L[ℝ] S} {g : (G →L[ℝ] G) → Q}
    {e : Chart.Equation o G (Rows S G K) (Rows S G K)}

private theorem eval_system (hw : Tendsto w l (𝓝 0))
    (hs : ∀ y, e.map y = (y.1,y.2.1 - y.1 (sp y.2.1 (g y.2.2)),J.comp y.2.1))
    (hA : BoundedCoeff l A) (hT : BoundedCoeff l T) (hL : BoundedCoeff l L)
    (hP : Evaluates l w L g P) :
    Evaluates l w (join A (join T L)) e.map
      (join A (join (T - column_update sp A T P) (fixed X J ⋄ T))) := by
  let Y := join A (join T L)
  have hY := join_bound hA (join_bound hT hL)
  have he : Evaluates l w Y (fun x => x.1) A :=
    Evaluates.linear (ContinuousLinearMap.fst ℝ _ _) hY
  have ht : Evaluates l w Y (fun x => x.2.1) T :=
    Evaluates.linear ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) hY
  let last : Rows S G K →L[ℝ] G →L[ℝ] G :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hp : Evaluates l w Y (fun x => g x.2.2) P := by
    refine ⟨hP.bounded,fun y hy => (hP.value y hy).trans (Agree.eq fun m =>
      Eventually.of_forall fun z => congrArg g ?_)⟩
    exact Secant.linear_jet last (Y ∘ Prod.fst) m y z
  have hq := eval_action hw he (eval_action hw (eval_map sp ht) hp)
  rw [show e.map = _ from funext hs]
  exact eval_join he (eval_join (eval_sub ht hq) ((Evaluates.constant J).compose ht hw))

/-- The first coordinate of the update is copied unchanged. Its measured
value may be given by any evaluation of the analytic table coefficients. -/
theorem sample_update (hw : PositiveScale l w) (hp : BoundedCoeff l p)
    (ho : Tendsto (fun n => origin (p n)) l (𝓝 o))
    (hb : e.base = (U o,C,0))
    (hs : ∀ y, e.map y = (y.1,y.2.1 - y.1 (sp y.2.1 (g y.2.2)),J.comp y.2.1))
    (hd : ∀ᶠ x in 𝓝 o, e.rhs x = (U x,0,1)) (hl : ∀ y, e.last y = y.2.2)
    (hU : ContinuousAt U o) (hA : Evaluates l w p U A)
    (hT : BoundedCoeff l T) (hT₀ : Tendsto (fun n => origin (T n)) l (𝓝 C))
    (hL : BoundedCoeff l L) (hL₀ : Tendsto (fun n => origin (L n)) l (𝓝 0))
    (hP : Evaluates l w L g P)
    (hn : Modulo l w u (fixed X J ⋄ T) (identity ℕ X G))
    (hr : Modulo l w u T (column_update sp A T P))
    (hi : Close l w ((identity ℕ X G + L) ⋄ R)
      (transfer (fun n => R (n+1)) u ⋄ (identity ℕ X X + derivative u))) :
    Nonempty (e.Sample l w p u R) := by
  have hY := join_bound hA.bounded (join_bound hT hL)
  have hz : Evaluates l w p (fun _ => (0 : G →L[ℝ] K)) 0 := by
    have h := Evaluates.constant (l := l) (a := w) (p := p) (0 : G →L[ℝ] K)
    simpa only [sub_self] using eval_sub h h
  have he : Evaluates l w p (fun _ => (1 : G →L[ℝ] G)) (identity ℕ X G) :=
    Evaluates.constant (ContinuousLinearMap.id ℝ G)
  have hm : Modulo l w u (T - column_update sp A T P) 0 := by
    simpa only [sub_self] using hr.sub (Modulo.refl u (column_update sp A T P))
  refine ⟨⟨join A (join T L),_,_,hY,?_,eval_system hw.zero hs hA.bounded hT hL hP,
    eval_congr hw.zero hp ho (eval_join hA (eval_join hz he)) (EventuallyEq.symm hd),
    join_modulo hw (Modulo.refl u A) (join_modulo hw hm hn),?_⟩⟩
  · rw [hb]
    exact (hA.limit ho hw.zero hU).prodMk_nhds (hT₀.prodMk_nhds hL₀)
  · let last : Rows S G K →L[ℝ] G →L[ℝ] G :=
      (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
    rw [show e.last = last from ContinuousLinearMap.ext hl]
    exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word
end
