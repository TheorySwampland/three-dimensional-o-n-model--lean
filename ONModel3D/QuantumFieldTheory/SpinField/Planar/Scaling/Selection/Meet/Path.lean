module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Flow

/-! Transfer the meeting estimate to all table weights along a short path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Asymptotics Filter

open Set

variable {ι E F T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {U : ℝ → Type*} [∀ r, NormedAddCommGroup (U r)] [∀ r, NormedSpace ℝ (U r)]
    {l : Filter ι} {y : ι → E} {w : ι → ℝ} {k : ℕ}
    {f : ι → FormalMultilinearSeries ℝ E E} {φ : ι → FormalMultilinearSeries ℝ E F}
    {raw : ι → FormalMultilinearSeries ℝ E T} {Y : ι → FormalMultilinearSeries ℝ F T}
    {g : ι → FormalMultilinearSeries ℝ F F} {Z : ι → T} {P : T →L[ℝ] F}

/-- Realization of the moving polynomials on all the weaker table spaces.
The comparison maps are contractions for the reserve in the table weight. -/
structure OnPath (A : Path.Flow F U) (k : ℕ) (Y : FormalMultilinearSeries ℝ F T)
    (g : FormalMultilinearSeries ℝ F F) (Z : T) (v : F) : Prop where
  start : A.v 0 = v
  drift : A.drift.actual = g.partialSum (k+1)
  project : ∀ r ∈ Ioc (0:ℝ) 1, ∃ L : T →L[ℝ] U r, ‖L‖ ≤ 1 ∧
    (A.table r).actual = L ∘ Y.partialSum (k+1) ∧ (A.table r).reference 0 = L Z

/-- The same starting constant works simultaneously for the continuum of
weights used in the ordered integral comparison. -/
theorem Coordinates.path (c : Coordinates l w P raw f φ Y g) (h : Small l y w)
    (hk : 1 ≤ k) (A : ι → Path.Flow F U)
    (ha : ∀ᶠ s in l, OnPath (A s) k (Y s) (g s) (Z s)
      (offset P (fun t => (Y t).comp (φ t)) Z s))
    (hr : (fun s => jet raw k y s - Z s) =O[l] error y w k 2)
    (hf : jet f k y =O[l] error y w k 2) :
    ∃ C > (0:ℝ), ∀ᶠ s in l, ∀ r ∈ Ioc (0:ℝ) 1,
      ((A s).table r).gap (A s).v 0 + ‖(A s).drift.actual ((A s).v 0)‖ ≤
        C * (‖(A s).v 0‖ ^ (k+1) + w s ^ 2) := by
  obtain ⟨C, hc, he⟩ := (c.endpoint h hk (by decide) rfl hr hf).2
  refine ⟨C, hc, ?_⟩
  filter_upwards [ha, he] with s hs hb
  intro r hR
  obtain ⟨L, hL, h₁, h₂⟩ := hs.project r hR
  rw [Path.Row.gap, h₁, h₂, Function.comp_apply, ← map_sub, hs.drift, hs.start]
  refine le_trans (add_le_add (le_trans (L.le_opNorm _) ?_) le_rfl) hb
  exact mul_le_of_le_one_left (norm_nonneg _) hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
