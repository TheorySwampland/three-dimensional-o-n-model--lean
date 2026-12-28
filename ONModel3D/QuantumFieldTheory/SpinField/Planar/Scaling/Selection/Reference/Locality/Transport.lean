module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality.Background

/-! Transport the two-ended problem through spatial weights or a
reflection. For the range constraint it suffices that every admissible
low input is carried to another admissible low input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality

open Boundary Response

variable {m : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {V E W F : Fin (m+1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace 𝕜 (W i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]

/-- The two norms can be very different as the depth increases.
No bound on the change of coordinates is imposed. -/
structure Transport (D : Chain 𝕜 V E) (G : Chain 𝕜 W F) where
  field : ∀ i, V i →ₗ[𝕜] W i
  low : ∀ i, E i →ₗ[𝕜] F i
  project : ∀ i v, G.Q i (field i v) = low i (D.Q i v)
  back : ∀ j x, low j.castSucc (D.R j x) = G.R j (low j.succ x)

namespace Transport

variable {D : Chain 𝕜 V E} {G : Chain 𝕜 W F} (P : Transport D G)

def apply (x : ∀ i, V i) : ∀ i, W i := fun i => P.field i (x i)

theorem terminal {w : ∀ i, V i} (hw : D.Q (Fin.last m) (w (Fin.last m)) = 0) :
    G.Q (Fin.last m) (P.apply w (Fin.last m)) = 0 := by
  rw [apply, P.project, hw, map_zero]

theorem range {w : ∀ i, V i} {j : Fin m}
    (hw : D.Q j.castSucc (w j.castSucc) ∈ (D.R j).range) :
    G.Q j.castSucc (P.apply w j.castSucc) ∈ (G.R j).range := by
  obtain ⟨z, hz⟩ := hw
  refine ⟨P.low j.succ z, ?_⟩
  rw [apply, P.project, ← hz]
  exact (P.back j z).symm

theorem background {U : E 0 → V 0} {T : ∀ j : Fin m, V j.castSucc → V j.succ}
    {U' : F 0 → W 0} {T' : ∀ j : Fin m, W j.castSucc → W j.succ}
    {b : E 0} {x : ∀ i, V i}
    (h : Background D U T b x)
    (hu : P.field 0 (U b) = U' (P.low 0 b))
    (ht : ∀ j : Fin m, P.field j.succ (T j (x j.castSucc)) =
      T' j (P.field j.castSucc (x j.castSucc))) :
    Background G U' T' (P.low 0 b) (P.apply x) := by
  refine ⟨?_, fun j => ?_, P.terminal h.terminal, fun j => P.range (h.range j)⟩
  · rw [apply, h.initial, hu]
  · simp only [apply, h.layer, ht]

theorem response {J : E 0 →L[𝕜] V 0} {L : ∀ j : Fin m, V j.castSucc →L[𝕜] V j.succ}
    {J' : F 0 →L[𝕜] W 0} {L' : ∀ j : Fin m, W j.castSucc →L[𝕜] W j.succ}
    {b : E 0} {y w : ∀ i, V i} (h : Normalized D J L y b w)
    (hj : ∀ b, P.field 0 (J b) = J' (P.low 0 b))
    (hl : ∀ (j : Fin m) v, P.field j.succ (L j v) = L' j (P.field j.castSucc v)) :
    Normalized G J' L' (P.apply y) (P.low 0 b) (P.apply w) := by
  refine ⟨?_, fun j => ?_, P.terminal h.terminal, fun j => P.range (h.range j)⟩
  · simp only [apply, ← map_add, h.initial, hj]
  · simp only [apply, ← map_add, h.layer, hl]

theorem target {y : ∀ i, V i} (hy : ∀ j : Fin m, y j.succ = D.A j (y j.castSucc))
    (ha : ∀ (j : Fin m) v, P.field j.succ (D.A j v) = G.A j (P.field j.castSucc v)) :
    ∀ j : Fin m, P.apply y j.succ = G.A j (P.apply y j.castSucc) := by
  intro j
  simp only [apply, hy, ha]

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality
