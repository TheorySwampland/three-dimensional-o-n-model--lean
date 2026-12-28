module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality.Change

/-! A bound for the original normalized response after applying spatial
weights. The spatial weight can change with the choice of input cell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality

open Response Boundary

variable {m : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V E : Fin (m+1) → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)] [∀ i, CompleteSpace (V i)]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
  {D : Chain 𝕜 V E} {ρ : 𝕜} {C δ : ℝ}
  {J : E 0 →L[𝕜] V 0} {L : ∀ j : Fin m, V j.castSucc →L[𝕜] V j.succ}
  {y w : ∀ i, V i} {b : E 0}

/-- The bound needs the weighted differences of operators. It has no
dependence on the norms of the full transfer maps. -/
theorem weighted (P : ∀ i, V i ≃L[𝕜] V i) (Q : ∀ i, E i ≃L[𝕜] E i)
    (h : Stable (reweight P Q D) ρ C) (hd : 0 ≤ δ) (hm : budget C * δ ≤ 1/2)
    (hj : ‖conjugate (Q 0) (P 0) (J - D.B 0)‖ ≤ δ)
    (hl : ∀ j, ‖conjugate (P j.castSucc) (P j.succ) (L j - D.A j)‖ ≤ ‖ρ‖ ^ j.succ.val * δ)
    (hy : ∀ j : Fin m, y j.succ = D.A j (y j.castSucc))
    (hs : Normalized D J L y b w) :
    ‖Q 0 b‖ ≤ Response.price C δ * ‖fun i => P i (y i)‖ ∧
    ∀ i, ‖P i (w i)‖ ≤ ‖ρ‖ ^ i.val * (Response.price C δ * ‖fun i => P i (y i)‖) := by
  let U := transport P Q D
  let J' := conjugate (Q 0) (P 0) J
  let L' (j : Fin m) := conjugate (P j.castSucc) (P j.succ) (L j)
  have ht := U.target hy (fun j v => (intertwine _ _ _ v).symm)
  have hn := U.response (J' := J') (L' := L') hs (fun c => (intertwine _ _ _ c).symm)
    (fun j v => (intertwine _ _ _ v).symm)
  exact estimate h hd hm (J := J') (L := L')
    (by simpa only [J', reweight, difference] using hj)
    (fun j => by simpa only [L', reweight, difference] using hl j) ht hn

/-- For a reflection the second system can be the same as the first.
The response transports exactly whenever the target does. -/
theorem mirror (P : Transport D D) (h : Stable D ρ C) (hd : 0 ≤ δ) (hm : budget C * δ ≤ 1/2)
    (hj : ‖J - D.B 0‖ ≤ δ) (hl : ∀ j, ‖L j - D.A j‖ ≤ ‖ρ‖ ^ j.succ.val * δ)
    (ej : ∀ c, P.field 0 (J c) = J (P.low 0 c))
    (el : ∀ (j : Fin m) v, P.field j.succ (L j v) = L j (P.field j.castSucc v))
    {y' w' : ∀ i, V i} {b' : E 0}
    (hy : ∀ j : Fin m, y' j.succ = D.A j (y' j.castSucc))
    (hs : Normalized D J L y b w) (hs' : Normalized D J L y' b' w')
    (he : P.apply y = y') : P.low 0 b = b' ∧ P.apply w = w' := by
  have hu := P.response hs ej el
  rw [he] at hu
  exact unique h hd hm hj hl hy hu hs'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality
