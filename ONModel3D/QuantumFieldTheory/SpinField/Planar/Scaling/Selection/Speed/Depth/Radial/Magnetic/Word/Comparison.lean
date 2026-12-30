module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Conjugate

/-! Compare the observed powers with those of the conjugate letter
step. The comparison uses one bounded multiplier for the whole sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology

variable {X G A B C : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {l : Filter ℕ} {w : ℕ → ℝ} {u : Family ℕ X X}
    {a : Family ℕ X A} {b : Family ℕ X B} {c : Family ℕ X C}

theorem eval_first {f : A → C} (b : Family ℕ X B) (h : Evaluates l w a f c) :
    Evaluates l w (join a b) (fun y => f y.1) c := by
  refine ⟨h.bounded,fun y hy => (h.value y hy).trans (Agree.eq fun m =>
    Eventually.of_forall fun z => congrArg f ?_)⟩
  exact Secant.linear_jet (ContinuousLinearMap.fst ℝ A B) (join a b ∘ Prod.fst) m y z

theorem eval_second {f : B → C} (a : Family ℕ X A) (h : Evaluates l w b f c) :
    Evaluates l w (join a b) (fun y => f y.2) c := by
  refine ⟨h.bounded,fun y hy => (h.value y hy).trans (Agree.eq fun m =>
    Eventually.of_forall fun z => congrArg f ?_)⟩
  exact Secant.linear_jet (ContinuousLinearMap.snd ℝ A B) (join a b ∘ Prod.fst) m y z

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ G]
    {R : Family ℕ X (X →L[ℝ] G)} {D : Family ℕ X (X →L[ℝ] X)}
    {L : Family ℕ X (G →L[ℝ] G)}

theorem power_comparison (k : ℕ) (J : X ≃L[ℝ] G)
    (hw : PositiveScale l w) (hu : (fun n => origin (u n)) =O[l] w)
    (hR : BoundedCoeff l R) (hi : Nondegenerate l R)
    (hR₀ : Tendsto (fun n => origin (R n)) l (𝓝 J.toContinuousLinearMap))
    (hD : BoundedCoeff l D) (hD₀ : Tendsto (fun n => origin (D n)) l (𝓝 0))
    (hL : BoundedCoeff l L) (hL₀ : Tendsto (fun n => origin (L n)) l (𝓝 0))
    (hm : Modulo l w u (L ⋄ R) (R ⋄ D)) :
    ∃ P P' : Family ℕ X (Network.Flow.Seq (G →L[ℝ] G)),
      Evaluates l w L (period_power k) P ∧
      Evaluates l w (join R D) (fun y => period_power k (conjugate J y)) P' ∧
      Modulo l w u P P' := by
  let Y := join R D
  let o : BasisPair X G := (J.toContinuousLinearMap,0)
  have hY := join_bound hR hD
  have ho : Tendsto (fun n => origin (Y n)) l (𝓝 o) := hR₀.prodMk_nhds hD₀
  obtain ⟨⟨c,hc⟩,he⟩ := conjugate_rule J
  let N := atTable c o Y
  have hN : Evaluates l w Y (conjugate J) N := Evaluates.field hc hY ho hw.zero
  have h₁ := eval_first D (Evaluates.self (w := w) hR)
  have h₂ := eval_second R (Evaluates.self (w := w) hD)
  have hs := (hN.compose h₁ hw.zero).close (h₁.compose h₂ hw.zero) hY ho hw he
  have heq := (hm.trans (hs.symm.modulo u)).cancel_right hi J.toLinearEquiv.finrank_eq hR
  have hN₀ := hN.limit ho hw.zero hc.analyticAt.continuousAt
  rw [show conjugate J o = 0 from conjugate_base J] at hN₀
  obtain ⟨t,ht⟩ := period_power_analytic (G := G) k
  refine ⟨_,_,Evaluates.field ht hL hL₀ hw.zero,?_,substitute_modulo ht hL hN.bounded hN₀ hw hu heq⟩
  refine hN.bind (Evaluates.field ht hN.bounded hN₀ hw.zero) hY ho hw.zero
    hc.analyticAt.continuousAt ?_
  rw [show conjugate J o = 0 from conjugate_base J]
  exact ht.analyticAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word
end
