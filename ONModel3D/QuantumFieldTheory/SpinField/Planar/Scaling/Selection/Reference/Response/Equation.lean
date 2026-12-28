module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response.Operator
import Mathlib.Tactic.Abel

/-! Recover the actual first-order transport from the linear
perturbation problem. All source directions use the same operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response

open Boundary

variable {m : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V E : Fin (m+1) → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {D : Chain 𝕜 V E} {ρ : 𝕜}
  {J : E 0 →L[𝕜] V 0} {L : ∀ j : Fin m, V j.castSucc →L[𝕜] V j.succ}

/-- The normalized response is the target plus the small correction.
The terminal low coordinates of the correction vanish. -/
structure Normalized (D : Chain 𝕜 V E) (J : E 0 →L[𝕜] V 0)
    (L : ∀ j : Fin m, V j.castSucc →L[𝕜] V j.succ) (y : ∀ i, V i)
    (b : E 0) (w : ∀ i, V i) : Prop where
  initial : y 0 + w 0 = J b
  layer : ∀ j : Fin m, y j.succ + w j.succ = L j (y j.castSucc + w j.castSucc)
  terminal : D.Q (Fin.last m) (w (Fin.last m)) = 0
  range : ∀ j : Fin m, D.Q j.castSucc (w j.castSucc) ∈ (D.R j).range

theorem normalized (hρ : ρ ≠ 0) (y : ∀ i, V i)
    (hy : ∀ j : Fin m, y j.succ = D.A j (y j.castSucc)) (x : E 0 × (∀ i, V i))
    (h : D.Solves (scale ρ (forcing ρ (L - D.A) y + change ρ (J - D.B 0) (L - D.A) x))
      x.1 (scale ρ x.2)) :
    Normalized D J L y x.1 (scale ρ x.2) := by
  have he : scale ρ (forcing ρ (L - D.A) y + change ρ (J - D.B 0) (L - D.A) x) =
      (Fin.cases (-y 0) (fun j => (L j - D.A j) (y j.castSucc)) : ∀ i, V i)
        + raw (fun b => (J - D.B 0) b) (fun j v => (L j - D.A j) v)
          (x.1, scale ρ x.2) := by
    rw [map_add]
    exact congrArg₂ (· + ·) (scale_inv hρ _) (scale_inv hρ _)
  rw [he] at h
  refine ⟨?_, fun j => ?_, h.terminal, h.range⟩
  · rw [h.initial]
    simp only [Pi.add_apply, raw, Fin.cases_zero, sub_apply]
    abel
  · rw [h.layer, hy, map_add]
    simp only [Pi.add_apply, raw, Fin.cases_succ, sub_apply]
    abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response
