module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Equivariance

/-! Transfer an unnormalized renewal in the letter columns to the
normalized renewal required by the period equation. -/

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
    {l : Filter ℕ} {w : ℕ → ℝ} {a : Family ℕ X V} {T : Family ℕ X (G →L[ℝ] K)}
    {R : Family ℕ X (X →L[ℝ] G)} {D : Family ℕ X (X →L[ℝ] X)}
    {Q : Family ℕ X (Flow.Seq (X →L[ℝ] X))} {u : Family ℕ X X}
    {k : ℕ} {v : V} {C : G →L[ℝ] K}

private theorem action_modulo {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {L L' : Family ℕ X (A →L[ℝ] B)} {p p' : Family ℕ X A}
    (hL : Modulo l w u L L') (hp : Modulo l w u p p')
    (hb : BoundedCoeff l L') (hb' : BoundedCoeff l p) :
    Modulo l w u (Series.apply L p) (Series.apply L' p') :=
  (hL.left (ContinuousLinearMap.id ℝ (A →L[ℝ] B)) hb').trans
    (hp.right (ContinuousLinearMap.id ℝ (A →L[ℝ] B)) hb)

private theorem pair_action_modulo {A B E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L L' : Family ℕ X E} {p p' : Family ℕ X A}
    (F : E →L[ℝ] A →L[ℝ] B) (hw : PositiveScale l w)
    (hL : Modulo l w u L L') (hp : Modulo l w u p p')
    (hb : BoundedCoeff l L') (hb' : BoundedCoeff l p) :
    Modulo l w u (Series.apply (Move.read F L) p) (Series.apply (Move.read F L') p') :=
  action_modulo (read_modulo F hw hL) hp (bounded_linear F hb) hb'

private theorem fixed_action_modulo {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {p p' : Family ℕ X A}
    (F : V →L[ℝ] A →L[ℝ] B) (ha : BoundedCoeff l a) (hp : Modulo l w u p p') :
    Modulo l w u (Series.apply (Move.read F a) p) (Series.apply (Move.read F a) p') :=
  hp.right (ContinuousLinearMap.id ℝ (A →L[ℝ] B)) (bounded_linear F ha)

theorem gather_modulo {T' : Family ℕ X (G →L[ℝ] K)}
    {P P' : Family ℕ X (Flow.Seq (G →L[ℝ] G))}
    (hw : PositiveScale l w) (ha : BoundedCoeff l a)
    (ht : Modulo l w u T T') (hp : Modulo l w u P P')
    (hT' : BoundedCoeff l T') (hP : BoundedCoeff l P) :
    Modulo l w u (gather_update hm hc a T P) (gather_update hm hc a T' P') := by
  unfold gather_update column_update
  exact fixed_action_modulo (A := Flow.Seq (G →L[ℝ] K)) (B := G →L[ℝ] K)
    (Flow.gather hm hc) ha (pair_action_modulo (A := Flow.Seq (G →L[ℝ] G))
      (B := Flow.Seq (G →L[ℝ] K)) Flow.spread hw ht hp hT' hP)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ G]
    {L : Family ℕ X (G →L[ℝ] G)} {U : Family ℕ X (X →L[ℝ] K)}

/-- The unnormalized renewal uses only powers of the derivative of
the letter step. No inverse response appears in that hypothesis. -/
theorem normalized_renewal (J : X ≃L[ℝ] G)
    (hw : PositiveScale l w) (hu : (fun n => origin (u n)) =O[l] w)
    (ha : BoundedCoeff l a) (ha₀ : Tendsto (fun n => origin (a n)) l (𝓝 v))
    (hT : BoundedCoeff l T) (hT₀ : Tendsto (fun n => origin (T n)) l (𝓝 C))
    (hR : BoundedCoeff l R) (hi : Nondegenerate l R)
    (hR₀ : Tendsto (fun n => origin (R n)) l (𝓝 J.toContinuousLinearMap))
    (hD : BoundedCoeff l D) (hD₀ : Tendsto (fun n => origin (D n)) l (𝓝 0))
    (hL : BoundedCoeff l L) (hL₀ : Tendsto (fun n => origin (L n)) l (𝓝 0))
    (he : Modulo l w u (L ⋄ R) (R ⋄ D))
    (ht : Close l w (T ⋄ R) U) (hQ : Evaluates l w D (period_power k) Q)
    (hr : Modulo l w u U (gather_update hm hc a U Q)) :
    ∃ P : Family ℕ X (Flow.Seq (G →L[ℝ] G)), Evaluates l w L (period_power k) P ∧
      Modulo l w u T (gather_update hm hc a T P) := by
  obtain ⟨P,P',hP,hP',hPP⟩ := power_comparison k J hw hu hR hi hR₀ hD hD₀ hL hL₀ he
  have h₁ := gather_modulo hm hc hw ha (ht.symm.modulo u) (Modulo.refl u Q)
    (chain_bounded hT hR) hQ.bounded
  have h₂ := renewal_close hm hc J hw ha ha₀ hT hT₀ hR hR₀ hD hD₀ hP' hQ
  have h₃ := gather_modulo hm hc hw ha (Modulo.refl u T) hPP.symm hT hP'.bounded
  refine ⟨P,hP,Modulo.cancel_right ?_ hi J.toLinearEquiv.finrank_eq hR⟩
  exact (ht.modulo u).trans (hr.trans (h₁.trans ((h₂.symm.modulo u).trans (h₃.before hR))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word
end
