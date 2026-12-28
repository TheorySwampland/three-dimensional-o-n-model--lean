module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Transport

/-! Passage from a single principalization chart to the path transport
used by the selection argument. The stationary letter displacement and
the endpoint in the resolution chart are separate variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Selection.Path Filter Set Asymptotics
open scoped Topology

variable {ι X E V H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : ℝ → Type*} [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {l : Filter ℕ} [l.NeBot] {F : Frame ι X E T} {h : (ι → ℝ) → H}
    {α : ι →₀ ℕ} {r K : ℝ} {k : ℕ}
    {x : ℕ → E} {w d : ℕ → ℝ} {f : E → E}
    {P : V →L[ℝ] E} {a : ℕ → X} {z : ℕ → V}
    {raw : ℕ → FormalMultilinearSeries ℝ X V} {u : ℕ → FormalMultilinearSeries ℝ X X}
    {φ : ℕ → FormalMultilinearSeries ℝ X E} {Y : ℕ → FormalMultilinearSeries ℝ E V}
    {g : ℕ → FormalMultilinearSeries ℝ E E}

def Frame.paths (F : Frame ι X E T) (A : ℕ → Moving E T) (y : ℕ → ι → ℝ)
    (i : ℕ → ι) (n : ℕ) : Flow E T := F.flow (A n) (y n) (i n)

/-- One high-order meeting per endpoint suffices. The two actual
estimates at the stationary letters are measured in the strongest
table norm and in the letter coordinates, respectively. -/
theorem Regular.transport (R : Regular l F h α r K)
    (A : ℕ → Moving E T) (y : ℕ → ι → ℝ) (i : ℕ → ι)
    (hk : α.degree ≤ k) (hy : Tendsto y l (𝓝 0))
    (hs : ∀ᶠ n in l, Smallest α (y n) (i n))
    (he : ∀ᶠ n in l, (A n).g 0 = x (n+1) - x n ∧
      F.b (y n) = f (x n) ∧ ‖h (y n)‖ = d n)
    (hc : Meet.Coordinates l w P raw u φ Y g) (ha : Meet.Small l a w)
    (hp : ∀ᶠ n in l, Meet.OnPath (F.paths A y i n) k (Y n) (g n) (z n)
      (Meet.offset P (fun j => (Y j).comp (φ j)) z n))
    (hr : (fun n => Meet.jet raw k a n - z n) =O[l] Meet.error a w k 2)
    (hu : Meet.jet u k a =O[l] Meet.error a w k 2)
    (hb : ∃ B, ∀ᶠ n in l, FieldControl (F.paths A y i n) k B (w n)) :
    Transport T l x w d f := by
  have hα := Nat.pos_of_ne_zero ((Finsupp.degree_eq_zero_iff α).not.mpr R.principal.active)
  have hn : 0 < (α.degree : ℝ) := Nat.cast_pos.mpr hα
  have ht : 1 < (α.degree : ℝ)⁻¹ * (k + 1 : ℝ) :=
    (one_lt_inv_mul₀ hn).mpr ((Nat.cast_le.mpr hk).trans_lt (lt_add_one _))
  obtain ⟨M, _, hm⟩ := hc.path ha (hα.trans_le hk) (F.paths A y i) hp hr hu
  obtain ⟨B, hv⟩ := hb
  let C := max (max B M) (max (K ^ 2) (max (‖F.J‖ * (K * K ^ 2))
    (K * K ^ (α.degree : ℝ)⁻¹)))
  have hB : B ≤ C := le_max_of_le_left (le_max_left _ _)
  have hM : M ≤ C := le_max_of_le_left (le_max_right _ _)
  have hK : K ^ 2 ≤ C := le_max_of_le_right (le_max_left _ _)
  have hJ : ‖F.J‖ * (K * K ^ 2) ≤ C :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hL : K * K ^ (α.degree : ℝ)⁻¹ ≤ C :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hy' := hy.norm
  rw [norm_zero] at hy'
  refine ⟨k, _, C, fun n => K * |y n (i n)|, fun n => K ^ 2 * ‖y n‖, F.paths A y i,
    inv_pos.mpr hn, ht, (sq_nonneg K).trans hK, ?_, ?_⟩
  · simpa only [mul_zero] using hy'.const_mul (K ^ 2)
  filter_upwards [hs, he, hp, hm, hv, hy'.eventually_le_const R.principal.radius,
    hy'.eventually_le_const zero_lt_one] with n hi hend hpath hmeet hfield hyr hy1
  obtain ⟨hg, hf, hd⟩ := hend
  rw [← hd]
  refine ⟨(R.length le_rfl hyr hy1 hi).trans (mul_le_mul_of_nonneg_right hL
    (Real.rpow_nonneg (norm_nonneg _) _)), R.bounds hyr hi.1 hpath hfield hmeet hB hM hK hJ,
    hg, ?_⟩
  change F.b (axis (y n) (i n) 1) = _
  rwa [axis_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
