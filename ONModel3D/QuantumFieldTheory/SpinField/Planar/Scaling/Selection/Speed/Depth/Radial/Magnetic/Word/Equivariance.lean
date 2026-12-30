module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Comparison

/-! The renewal functional acts on the left. A conjugation of the powers
can therefore be removed by reading its columns in the letter variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series Network
open Move Secant
open scoped Topology

variable {X G K V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [CompleteSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m : ℕ → V →L[ℝ] K →L[ℝ] K} {c : ℕ → ℝ}
    (hm : ∀ n, ‖m n‖ ≤ c n) (hc : Summable c)

/-- A complete compensated sequence, paired with the powers of a long step. -/
def gather_update (a : Family ℕ X V) (T : Family ℕ X (G →L[ℝ] K))
    (P : Family ℕ X (Flow.Seq (G →L[ℝ] G))) : Family ℕ X (G →L[ℝ] K) :=
  column_update Flow.spread (Move.read (Flow.gather hm hc) a) T P

private theorem gather_power (a : V) (T : G →L[ℝ] K) (R : X →L[ℝ] G)
    (P : Flow.Seq (G →L[ℝ] G)) (Q : Flow.Seq (X →L[ℝ] X))
    (h : ∀ n, (P n).comp R = R.comp (Q n)) :
    (Flow.gather hm hc a (Flow.spread T P)).comp R =
      Flow.gather hm hc a (Flow.spread (T.comp R) Q) := by
  let M := (ContinuousLinearMap.compL ℝ X G K).flip R
  have h₁ := M.hasSum (Flow.gather_apply hm hc a (Flow.spread T P))
  have h₂ := Flow.gather_apply hm hc a (Flow.spread (T.comp R) Q)
  refine HasSum.unique h₁ ?_
  refine h₂.congr_fun fun n => ?_
  change ((m n a).comp (T.comp (P n))).comp R = (m n a).comp ((T.comp R).comp (Q n))
  simp only [ContinuousLinearMap.comp_assoc]
  exact congrArg (fun x => (m n a).comp (T.comp x)) (h n)

variable {l : Filter ℕ} {w : ℕ → ℝ} {a : Family ℕ X V} {T : Family ℕ X (G →L[ℝ] K)}
    {R : Family ℕ X (X →L[ℝ] G)} {D : Family ℕ X (X →L[ℝ] X)}
    {P : Family ℕ X (Flow.Seq (G →L[ℝ] G))} {Q : Family ℕ X (Flow.Seq (X →L[ℝ] X))}
    {k : ℕ} {v : V} {C : G →L[ℝ] K}

theorem renewal_close [CompleteSpace X] [CompleteSpace G] (J : X ≃L[ℝ] G)
    (hw : PositiveScale l w) (ha : BoundedCoeff l a)
    (ha₀ : Tendsto (fun n => origin (a n)) l (𝓝 v))
    (hT : BoundedCoeff l T) (hT₀ : Tendsto (fun n => origin (T n)) l (𝓝 C))
    (hR : BoundedCoeff l R) (hR₀ : Tendsto (fun n => origin (R n)) l (𝓝 J.toContinuousLinearMap))
    (hD : BoundedCoeff l D) (hD₀ : Tendsto (fun n => origin (D n)) l (𝓝 0))
    (hP : Evaluates l w (join R D) (fun y => period_power k (conjugate J y)) P)
    (hQ : Evaluates l w D (period_power k) Q) :
    Close l w (gather_update hm hc a T P ⋄ R) (gather_update hm hc a (T ⋄ R) Q) := by
  let Y := join (join a T) (join R D)
  let p₀ := ((v,C),(J.toContinuousLinearMap,(0 : X →L[ℝ] X)))
  have hY := join_bound (join_bound ha hT) (join_bound hR hD)
  have ho : Tendsto (fun n => origin (Y n)) l (𝓝 p₀) :=
    (ha₀.prodMk_nhds hT₀).prodMk_nhds (hR₀.prodMk_nhds hD₀)
  have he := eval_first (join R D) (eval_first T (Evaluates.self (w := w) ha))
  have ht := eval_first (join R D) (eval_second a (Evaluates.self (w := w) hT))
  have hr := eval_second (join a T) (eval_first D (Evaluates.self (w := w) hR))
  have h₁ := eval_action hw.zero (eval_map (Flow.gather (W := G) hm hc) he)
    (eval_action hw.zero (eval_map Flow.spread ht) (eval_second (join a T) hP))
  have h₂ := eval_action hw.zero (eval_map (Flow.gather (W := X) hm hc) he)
    (eval_action hw.zero (eval_map Flow.spread (ht.compose hr hw.zero))
      (eval_second (join a T) (eval_second R hQ)))
  refine (h₁.compose hr hw.zero).close h₂ hY ho hw ?_
  have hp : Tendsto Prod.snd (𝓝 p₀) (𝓝 p₀.2) := continuous_snd.tendsto _
  filter_upwards [hp.eventually (conjugate_powers J k)] with x hx
  exact gather_power hm hc x.1.1 x.1.2 x.2.1 _ _ hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word
end
