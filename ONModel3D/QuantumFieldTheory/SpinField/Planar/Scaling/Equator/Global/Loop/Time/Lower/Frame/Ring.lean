module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Drawing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Annulus.Phase

/-! The annular reset drawings put a motion that is local throughout a large
square into a small square together with the exterior magnetic record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory
open Recovery.Plane.Arm.Product (Code)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.GNS.Spectrum.Completion (Generated)
open UniqueCFT.Entropy.PulseWord.Algebra (anti join le_join_left)
open Light.Symmetry (Inside Frames remote)
open Contact (openSquare)

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {j : E →ₗᵢ[ℂ] H} {D : VonNeumannAlgebra H}

/-- Two positive resets in a two-hole drawing. A phase preserving commutation of the
algebras of the two control windows X and Y also preserves commutation of the resets. -/
structure Resets {g : Fin 2 → Halo} {t : ℝ} (d : Drawing Ω M j D g t) (X Y : Set ℂ) where
  T : Recovery.Plane.Arm.Product.Reset.Table Code Code Code
  base : T.ρ = d.q.base
  first : T.μ = d.q.slot 0
  second : T.ν = d.q.slot 1
  left : Lp ℂ 2 T.law →L[ℂ] Lp ℂ 2 T.law
  right : Lp ℂ 2 T.law →L[ℂ] Lp ℂ 2 T.law
  acts_left : T.Acts left T.left
  acts_right : T.Acts right T.right
  compatible : ∀ (F : Code × (Fin 2 → Code) → Circle) (hF : Measurable F),
    (∀ A ∈ M X, ∀ B ∈ M Y,
      Commute ((rotate d.e.U F hF).conjStarAlgEquiv A) B) →
    let E := (twoSlots d.q T base first second).trans d.e.U
    Commute ((rotate d.e.U F hF).conjStarAlgEquiv (E.conjStarAlgEquiv left))
      (E.conjStarAlgEquiv right)

/-- A two-hole drawing for a square inside a frame. Its first hole contains the
square, the control windows stay disjoint inside the doubled frame, and the
record on the first side splits between the larger square and the exterior. -/
structure Ring (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (j : E →ₗᵢ[ℂ] H)
    (D : VonNeumannAlgebra H) (r : ℝ) (z : ℂ) (a b : ℝ) where
  g : Fin 2 → Halo
  t : ℝ
  d : Drawing Ω M j D g t
  X : Set ℂ
  Y : Set ℂ
  resets : Resets d X Y
  inner : openSquare z a ⊆ (g 0).hole t
  open_left : IsOpen X
  open_right : IsOpen Y
  apart : Disjoint X Y
  inside : X ⊆ openSquare 0 (2*r) ∧ Y ⊆ openSquare 0 (2*r)
  splits : ∀ s hs, d.e.U.conjStarAlgEquiv (d.q.side 0 s hs) ∈
    join (M (openSquare z b)) (remote M D r)

/-- A magnetic motion preserving locality in the doubled frame is confined to
the enlarged square and the exterior record. -/
theorem Ring.confine {r : ℝ} {z : ℂ} {a b : ℝ} (h : Ring Ω M j D r z a b)
    (G : Generated M) (hD : D ≤ D.commutant) (hab : a ≤ b) {u : Motion H}
    (hu : u.toLinearIsometry.toContinuousLinearMap ∈ D)
    (hloc : ∀ {X Y : Set ℂ}, IsOpen X → IsOpen Y → X ⊆ openSquare 0 (2*r) →
      Y ⊆ openSquare 0 (2*r) → Disjoint X Y → conjugate u (M X) ≤ (M Y).commutant) :
    conjugate u (M (openSquare z a)) ≤ join (M (openSquare z b)) (remote M D r) := by
  obtain ⟨F,hF,he⟩ := exists_rotation h.d.e hD h.d.multipliers hu
  have hz : openSquare z a ⊆ openSquare z b := fun w hw =>
    ⟨hw.1.trans_le hab, hw.2.trans_le hab⟩
  refine annular_of_phase h.d.q h.resets.T h.resets.base h.resets.first h.resets.second h.d.e
    _ _ ((G.mono hz).trans (le_join_left _ _)) ?_ h.splits hF he h.resets.left h.resets.right
    h.resets.acts_left h.resets.acts_right ?_
  · intro s hs
    exact anti (G.mono h.inner) (h.d.remote 1 0 (by decide) s hs)
  · have hc := hloc h.open_left h.open_right h.inside.1 h.inside.2 h.apart
    rw [he]
    refine h.resets.compatible F hF fun A hA B hB => ?_
    rw [← he]
    exact (VonNeumannAlgebra.mem_commutant_iff.mp
      (hc (UniqueCFT.Geometry.Wedge.mem_conjugate.mpr (by
        rwa [StarAlgEquiv.symm_apply_apply]))) _ hB).symm

/-- Four-hole drawings, their refinements and the annular resets supply the frames. -/
theorem frames_of_drawings (G : Generated M)
    (hlocal : ∀ {A B : Set ℂ}, IsOpen B → Disjoint A B → M A ≤ (M B).commutant)
    (hD : D ≤ D.commutant) (hc : IsClosed (range j))
    (h : ∀ (r : ℝ) (hr : 0 < r), ∃ t ∈ Ioo (0:ℝ) 1,
      ∃ d : Drawing Ω M j D (fun i => (big r hr i).halo) t, Sections d.q ∧
        ∀ (i k : ℕ) (high : Bool), closure (basis i).large ⊆ openSquare 0 (2*r) →
          closure (basis k).large ⊆ openSquare 0 (2*r) → (basis i).Before high (basis k) →
          Nonempty (Fine d (basis i) (basis k) high))
    (hring : ∀ (r : ℝ) (z : ℂ) (a b : ℝ), 0 < r → 0 < a → a < b →
      closure (openSquare z b) ⊆ openSquare 0 r → Nonempty (Ring Ω M j D r z a b)) :
    Frames Ω M j D := by
  refine frames_of_charts hc fun r hr => ?_
  obtain ⟨t,ht,d,hs,hf⟩ := h r hr
  refine ⟨d.q,d.e,hs,d.multipliers,fun f hf' z a b ha hab hz => ?_⟩
  obtain ⟨w⟩ := hring r z a b hr ha hab hz
  exact w.confine G hD hab.le (act_mem d.e d.multipliers hf')
    fun hX hY hXr hYr hXY => interior G hlocal ht hs hf hf' hX hY hXr hYr hXY

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
