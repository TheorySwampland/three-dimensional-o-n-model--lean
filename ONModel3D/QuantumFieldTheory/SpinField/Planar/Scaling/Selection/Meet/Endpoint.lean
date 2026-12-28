module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Multiplier

/-! High order meeting in the two coordinate systems. The letter chart
and the magnetic chart may be modeled on different normed spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Asymptotics Filter Finset
open scoped Topology

variable {ι E F T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {l : Filter ι} {y : ι → E} {v : ι → F} {w : ι → ℝ} {k N : ℕ}
    {f : ι → FormalMultilinearSeries ℝ E E} {φ : ι → FormalMultilinearSeries ℝ E F}
    {raw : ι → FormalMultilinearSeries ℝ E T} {Y : ι → FormalMultilinearSeries ℝ F T}
    {g : ι → FormalMultilinearSeries ℝ F F} {Z : ι → T} {P : T →L[ℝ] F}

/-- Identities in the bounded coefficient ring at the moving base.
Both corrections belong to the same drift ideal. -/
structure Coordinates (l : Filter ι) (w : ι → ℝ) (P : T →L[ℝ] F)
    (raw : ι → FormalMultilinearSeries ℝ E T) (f : ι → FormalMultilinearSeries ℝ E E)
    (φ : ι → FormalMultilinearSeries ℝ E F) (Y : ι → FormalMultilinearSeries ℝ F T)
    (g : ι → FormalMultilinearSeries ℝ F F) : Prop where
  letter : BoundedCoeff l f
  column : BoundedCoeff l φ
  table : BoundedCoeff l Y
  drift : BoundedCoeff l g
  center : ∀ s, φ s 0 = 0
  inverse : LowerBound l φ
  project : ∀ s i, 0 < i → ∀ x : E, φ s i (fun _ => x) =
    P (((Y s).comp (φ s)) i (fun _ => x))
  correction : Multiple l w (fun s => (Y s).comp (φ s) - raw s) f
  transport : Multiple l w (fun s => (g s).comp (φ s)) f

theorem BoundedCoeff.centered {p : ι → FormalMultilinearSeries ℝ E F}
    (hp : BoundedCoeff l p) (h₀ : ∀ s, p s 0 = 0)
    (hy : Tendsto y l (𝓝 0)) (k : ℕ) :
    Tendsto (jet p k y) l (𝓝 0) := by
  have hz (s : ι) : jet p 0 y s = 0 := by
    simp only [jet_eq_sum, Nat.zero_add, sum_range_one, term, h₀, _root_.zero_apply]
  have h := hp.tail hy (Nat.zero_le k)
  simp only [hz, sub_zero] at h
  exact h.trans_tendsto (by simpa using hy.norm)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ T] in
private theorem join_bound {u : ι → T} {v : ι → F}
    (h : Small l y w) (hu : u =O[l] error y w k N) (hv : v =O[l] error y w k N) :
    ∃ C > (0:ℝ), ∀ᶠ s in l, ‖u s‖ + ‖v s‖ ≤ C * (‖y s‖ ^ (k+1) + w s ^ N) := by
  obtain ⟨C, hc, hC⟩ := (hu.norm_left.add hv.norm_left).exists_pos
  refine ⟨C, hc, ?_⟩
  filter_upwards [hC.bound, h.error_nonneg k N] with s hs he
  rw [Real.norm_of_nonneg he, Real.norm_of_nonneg (add_nonneg (norm_nonneg _)
    (norm_nonneg _))] at hs
  exact hs

/-- At the stationary letter displacement, the raw and corrected tables
have the same accuracy. The transported drift vanishes to that accuracy. -/
theorem Coordinates.corrected (c : Coordinates l w P raw f φ Y g) (h : Small l y w)
    (hr : (fun s => jet raw k y s - Z s) =O[l] error y w k N)
    (hf : jet f k y =O[l] error y w k N) :
    (fun s => jet (fun t => (Y t).comp (φ t)) k y s - Z s) =O[l] error y w k N ∧
      jet (fun t => (g t).comp (φ t)) k y =O[l] error y w k N := by
  refine ⟨?_, c.transport.evaluate c.letter h hf⟩
  have hc := c.correction.evaluate c.letter h hf
  refine (hc.add hr).congr_left fun s => ?_
  simp only [jet_eq_sum, term, FormalMultilinearSeries.sub_apply, _root_.sub_apply, sum_sub_distrib,
    sub_add_sub_cancel]

/-- The starting estimate for a short path. Each error is measured in
its own coordinates. Constants are uniform on the filter of visits. -/
theorem Coordinates.endpoint (c : Coordinates l w P raw f φ Y g) (h : Small l y w)
    (hk : 1 ≤ k) (hN : 0 < N)
    (hv : v = offset P (fun s => (Y s).comp (φ s)) Z)
    (hr : (fun s => jet raw k y s - Z s) =O[l] error y w k N)
    (hf : jet f k y =O[l] error y w k N) :
    (∃ C > (0:ℝ), ∀ᶠ s in l,
      ‖jet raw k y s - Z s‖ + ‖jet (fun t => (Y t).comp (φ t)) k y s - Z s‖ ≤
        C * (‖y s‖ ^ (k+1) + w s ^ N)) ∧
    (∃ C > (0:ℝ), ∀ᶠ s in l,
      ‖jet Y k v s - Z s‖ + ‖jet g k v s‖ ≤ C * (‖v s‖ ^ (k+1) + w s ^ N)) := by
  obtain ⟨hY, hg⟩ := c.corrected h hr hf
  refine ⟨join_bound h hr hY, ?_⟩
  have he : (fun s => jet φ k y s - v s) =O[l] error y w k N := by
    rw [hv]
    exact projected c.center c.project hY
  have hv₀ : Tendsto v l (𝓝 0) := by
    simpa only [sub_sub_cancel, sub_zero] using (c.column.centered c.center h.displacement k).sub
      (he.trans_tendsto (h.error_zero hN k))
  have hc := c.inverse.change_error c.column c.center h hv₀ hk he
  have hY' := c.column.substitute c.table c.center h hv₀ hN he
  have hg' := c.column.substitute c.drift c.center h hv₀ hN he
  refine join_bound (y := v) (w := w) (k := k) (N := N)
    ⟨hv₀, h.speed, h.nonneg⟩ ?_ ((hg'.congr_of_sub.mpr hg).trans hc)
  exact ((hY'.add hY).congr_left fun _ => sub_add_sub_cancel _ _ _).trans hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
