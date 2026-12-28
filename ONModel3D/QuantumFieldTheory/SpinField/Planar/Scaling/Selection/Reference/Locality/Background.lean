module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response.Background

/-! Uniqueness of the zero-source adjustment in the working ball. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality

open Boundary Response

variable {m : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V E : Fin (m+1) → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {D : Chain 𝕜 V E} {ρ : 𝕜} {C δ r : ℝ} {u u' : ∀ i, V i} {b b' : E 0}

omit [∀ i, NormedSpace 𝕜 (E i)] in
theorem ball (hr : ρ ≠ 0) (hb : ‖b‖ ≤ r) (hu : ∀ i, ‖u i‖ ≤ ‖ρ‖ ^ i.val * r) :
    ‖(b, scale ρ⁻¹ u)‖ ≤ r :=
  norm_prod_le_iff.mpr ⟨hb, (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hb)).mpr
    (fun i => Response.cancel hr (hu i))⟩

variable [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (E i)]
    {U : E 0 → V 0} {T : ∀ j : Fin m, V j.castSucc → V j.succ} (h : Stable D ρ C)
include h

theorem origin (hs : Background D U T b u) :
    h.output (weighted ρ (fun c => U c - D.B 0 c) (fun j v => T j v - D.A j v)
      (b, scale ρ⁻¹ u)) = (b, scale ρ⁻¹ u) := by
  apply identify h
  unfold weighted
  rw [scale_inv h.unit]
  change D.Solves (raw _ _ (b, scale ρ (scale ρ⁻¹ u))) b (scale ρ (scale ρ⁻¹ u))
  rw [scale_inv h.unit]
  refine ⟨?_, fun j => ?_, hs.terminal, hs.range⟩
  · simpa [raw] using hs.initial
  · simpa [raw] using hs.layer j

theorem equal (hd : 0 ≤ δ) (hm : budget C * δ ≤ 1/2)
    (hu : ∀ b, ‖b‖ ≤ r → ∀ c, ‖c‖ ≤ r →
      ‖U b - D.B 0 b - (U c - D.B 0 c)‖ ≤ δ * ‖b-c‖)
    (hl : ∀ j : Fin m, ∀ b, ‖b‖ ≤ r → ∀ c, ‖c‖ ≤ r →
      ‖T j b - D.A j b - (T j c - D.A j c)‖ ≤ ‖ρ‖ * δ * ‖b-c‖)
    (hs : Background D U T b u) (hb : ‖b‖ ≤ r) (hx : ∀ i, ‖u i‖ ≤ ‖ρ‖ ^ i.val * r)
    (hs' : Background D U T b' u') (hb' : ‖b'‖ ≤ r) (hx' : ∀ i, ‖u' i‖ ≤ ‖ρ‖ ^ i.val * r) :
    b = b' ∧ u = u' := by
  have he := compare h hm (origin h hs) (origin h hs')
    (lipschitz h.unit h.small hd hu hl (ball h.unit hb hx) (ball h.unit hb' hx'))
  refine ⟨congrArg Prod.fst he, ?_⟩
  have hf : scale ρ (scale ρ⁻¹ u) = scale ρ (scale ρ⁻¹ u') :=
    congrArg (fun z => scale ρ z.2) he
  rwa [scale_inv h.unit, scale_inv h.unit] at hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality
