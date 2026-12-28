module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response.Linear
import Mathlib.Tactic.Abel

/-! Characterization of an already chosen response by its equations.
The argument can thus be repeated with different spatial weights
without changing the microscopic source. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality

open Boundary Response

variable {m : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V E : Fin (m+1) → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)] [∀ i, CompleteSpace (V i)]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
  {D : Chain 𝕜 V E} {ρ : 𝕜} {C : ℝ} (h : Stable D ρ C)

include h

/-- Every solution satisfying the range constraints comes from the
same linear operator. -/
theorem identify {a u : ∀ i, V i} {b : E 0}
    (hs : D.Solves (scale ρ a) b (scale ρ u)) : h.output a = (b,u) := by
  have he : h.solve a = pack D u := h.unique a (h.fixed a) (packed hs h.unit)
  change (D.adjust ρ 0 (a, h.solve a), D.rebuild (h.solve a)) = (b,u)
  rw [he, adjust_zero hs, unpack]

variable {J : E 0 →L[𝕜] V 0} {L : ∀ j : Fin m, V j.castSucc →L[𝕜] V j.succ}
    {y : ∀ i, V i}

theorem fixed (hy : ∀ j : Fin m, y j.succ = D.A j (y j.castSucc))
    (x : E 0 × (∀ i, V i)) (hs : Normalized D J L y x.1 (scale ρ x.2)) :
    h.output (forcing ρ (L - D.A) y + change ρ (J - D.B 0) (L - D.A) x) = x := by
  have he : scale ρ (forcing ρ (L - D.A) y + change ρ (J - D.B 0) (L - D.A) x) =
      (Fin.cases (-y 0) (fun j => (L j - D.A j) (y j.castSucc)) : ∀ i, V i)
        + raw (fun b => (J - D.B 0) b) (fun j v => (L j - D.A j) v)
          (x.1, scale ρ x.2) := by
    rw [map_add]
    exact congrArg₂ (· + ·) (scale_inv h.unit _) (scale_inv h.unit _)
  apply identify h (b := x.1) (u := x.2)
  rw [he]
  refine ⟨?_, fun j => ?_, hs.terminal, hs.range⟩
  · simp only [Pi.add_apply, raw, Fin.cases_zero, sub_apply]
    rw [← hs.initial]
    abel
  · simp only [Pi.add_apply, raw, Fin.cases_succ, sub_apply]
    have hm := hs.layer j
    rw [hy, map_add] at hm
    apply add_left_cancel (a := D.A j (y j.castSucc))
    rw [hm]
    abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality
