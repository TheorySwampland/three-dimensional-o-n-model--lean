module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.CutFamily
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Move
public import MaximalCorrelation.Axis

/-!
# Physical gap and lattice cut

We use the coordinate and diagonal moves of the ordered-phase
construction. A finite system of physical cuts that is strict at one
configuration has a common positive lattice gap near it.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart

open Critical Metric Filter Function QFTInfra.Foundation OrderedPhase Finset
open scoped Topology
open QFTInfra.LatticeMaximalCorrelation (Normal)


variable {n : ℕ}

/-- The transfer normal for a real axis or a face diagonal. -/
def latticeNormal : Wick.Normal → Normal
  | .axis d => .axis d
  | .diagonal d e h => .diag d e h 1 (.inl rfl)

/-- Integer displacement of the high side of one cut. -/
def direction (w : Wick.Normal) (S : Finset (Fin n)) : Fin n → Site :=
  fun i => if i ∈ S then (latticeNormal w).v else 0

theorem cast_normal (w : Wick.Normal) (d : Fin 3) :
    ((latticeNormal w).v d : ℝ) = w.vector d := by
  cases w with
  | axis i =>
    by_cases h : d = i <;> simp [latticeNormal, Wick.Normal.vector, h]
  | diagonal i j hij =>
    by_cases h : d = i <;> by_cases h' : d = j <;>
      simp [latticeNormal, Wick.Normal.vector, h, h', hij, hij.symm]

theorem position_move (a : Spacing) (x : Fin n → Site) (w : Wick.Normal)
    (S : Finset (Fin n)) (p : ℤ) :
    position a ∘ (x + p • direction w S) =
      Wick.move w S ((p : ℝ) * a.val) (position a ∘ x) := by
  funext i d
  by_cases hi : i ∈ S
  · simp only [comp_apply, position, Pi.add_apply, Pi.smul_apply, direction, hi,
      ite_true, Wick.move, Int.cast_add]
    simp only [smul_eq_mul, Int.cast_mul, cast_normal]
    ring
  simp [position, Wick.move, direction, hi]

theorem move_dist (w : Wick.Normal) (S : Finset (Fin n)) (t : ℝ) (x y : Config 2 n) :
    dist (Wick.move w S t x) (Wick.move w S t y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  congr 1
  funext i
  by_cases h : i ∈ S <;> simp [Wick.move, h]

theorem lattice_gap (w : Wick.Normal) {δ : ℝ} (hδ : 0 < δ) (a : Spacing)
    (x y : Site) (h : δ < w.level (position a x) - w.level (position a y)) :
    δ ≤ a.val * (((latticeNormal w).ht x - (latticeNormal w).ht y : ℤ) : ℝ) := by
  cases w with
  | axis d =>
    simp [latticeNormal, Wick.Normal.level, position] at h ⊢
    linarith
  | diagonal i j hij =>
    simp [latticeNormal, Wick.Normal.level, position] at h ⊢
    linarith

variable {ι : Type} [Finite ι] {y : Config 2 n}
    {w : ι → Wick.Normal} {S : ι → Finset (Fin n)}

private theorem gaps_near (hy : Injective y) (hg : ∀ p, Wick.gap (w p) (S p) y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ closedBall y δ, Injective z ∧
      ∀ p, ∀ i ∈ S p, ∀ j ∉ S p, δ < (w p).level (z i) - (w p).level (z j) := by
  have hi : ∀ᶠ u : ℝ × Config 2 n in 𝓝 (0, y), Injective u.2 :=
    ((isOpen_injective_config n).preimage continuous_snd).mem_nhds hy
  have he : ∀ᶠ u : ℝ × Config 2 n in 𝓝 (0, y),
      ∀ p, ∀ i ∈ S p, ∀ j ∉ S p, u.1 < (w p).level (u.2 i) - (w p).level (u.2 j) := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun i =>
      eventually_all.mpr fun hi => eventually_all.mpr fun j => eventually_all.mpr fun hj => ?_
    have hc (l : Fin n) : Continuous (fun u : ℝ × Config 2 n => (w p).level (u.2 l)) :=
      (w p).continuous_level.comp ((continuous_apply l).comp continuous_snd)
    exact continuous_fst.continuousAt.eventually_lt ((hc i).sub (hc j)).continuousAt
      (sub_pos.mpr (hg p j hj i hi))
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (hi.and he)
  refine ⟨r / 2, half_pos hr, fun z hz => hr' (a := (r / 2, z)) ?_⟩
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
  exact ⟨half_lt_self hr, (mem_closedBall.mp hz).trans_lt (half_lt_self hr)⟩

/-- A single neighborhood, radius and bound work for all the specified
cuts and for the original lattice value. -/
theorem CutFamily.near {a : ℕ → Spacing} {F : ℕ → (Fin n → Site) → ℝ}
    (hc : CutFamily a F) (hy : Injective y) (hg : ∀ p, Wick.gap (w p) (S p) y) :
    ∃ δ R M : ℝ, 0 < δ ∧ 0 < R ∧ 0 ≤ M ∧
      ∀ᶠ k in atTop, ∀ x : Fin n → Site, position (a k) ∘ x ∈ closedBall y δ →
        |F k x| ≤ M ∧ ∀ p, CutDisk (a k) (F k) x (direction (w p) (S p)) (2 * R) M := by
  obtain ⟨δ, hδ, hb⟩ := gaps_near hy hg
  obtain ⟨R, M, hR, hM, he⟩ := hc _ (isCompact_closedBall y δ)
    (fun z hz => (hb z hz).1) δ hδ
  refine ⟨δ, R / 2, M, hδ, half_pos hR, hM, ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  filter_upwards [he] with k hk
  intro x hx
  have hd := hk x hx (.axis 0) ∅ (by simp)
  refine ⟨hd.bound hR, fun p => hk x hx (latticeNormal (w p)) (S p) ?_⟩
  exact fun i hi j hj => lattice_gap _ hδ _ _ _ ((hb _ hx).2 p i hi j hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart
end
