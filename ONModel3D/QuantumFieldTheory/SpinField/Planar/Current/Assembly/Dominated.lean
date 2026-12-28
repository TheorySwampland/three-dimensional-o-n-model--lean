module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Unique

/-!
# The Ward identity of a lattice limit at separated points

The angle is constant near every spectator. Its gradient then keeps the
current away from them, and the cell integrals converge on a compact set
of separated points. The spectators can be spins and currents.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Stress (position)
open Lattice.Contact (gradient gradient_apply gradient_compact angle angle_apply bondMean
  bondAngle_far bondMean_near bondMean_le bondMean_tendsto position_cell position_step norm_step)
open Lattice.Bound (IsLimit tendsto_cell)
open Metric Set
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
  {a : ℕ → Spacing} {H : Mixed} {n : ℕ} {l : Fin n → Label} {y : Config 2 n} {ξ : RealTest}
  {ε : ℝ} {c : Fin n → ℝ}

theorem cons_injective {p : Point 2} (hy : Function.Injective y) (hp : ∀ k, p ≠ y k) :
    Function.Injective (Fin.cons p y : Config 2 (n + 1)) :=
  Fin.cons_injective_iff.mpr ⟨fun ⟨k, hk⟩ => hp k hk.symm, hy⟩

theorem cell_cons (b : Spacing) (p : Point 2) (y : Config 2 n) :
    Collision.cell b ∘ (Fin.cons p y : Config 2 (n + 1)) =
      Fin.cons (Collision.cell b p) (Collision.cell b ∘ y) := by
  funext k
  refine Fin.cases rfl (fun j => ?_) k
  rfl

/-- The angle takes a fixed value on one ball around each spectator. -/
def Locked (ξ : RealTest) (y : Config 2 n) (c : Fin n → ℝ) (ε : ℝ) : Prop :=
  ∀ k p, dist p (y k) < ε → ξ p = c k

theorem exists_locked (h : ∀ k, ∃ c : ℝ, ∀ᶠ p in 𝓝 (y k), ξ p = c) :
    ∃ (c : Fin n → ℝ) (ε : ℝ), 0 < ε ∧ Locked ξ y c ε := by
  choose c hc using h
  have h (k : Fin n) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p, dist p (y k) < ε → ξ p = c k := by
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp (hc k)
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε p hp
    exact hd (hp.trans hε.2)
  obtain ⟨ε, h, hε⟩ := ((eventually_all.mpr h).and self_mem_nhdsWithin).exists
  exact ⟨c, ε, hε, h⟩

theorem Locked.gradient_zero (h : Locked ξ y c ε) {k : Fin n} {p : Point 2}
    (hp : dist p (y k) < ε) (i : Fin 3) : gradient ξ i p = 0 := by
  have he : ξ =ᶠ[𝓝 p] fun _ => c k := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hp)] with q hq
    exact h k q (mem_ball.mp hq)
  rw [gradient_apply, he.fderiv_eq, fderiv_fun_const]
  rfl

theorem Locked.mean_zero (h : Locked ξ y c ε) {k : Fin n} {p : Point 2} {b : Spacing}
    (hb : 4 * b.val < ε) (hp : dist p (y k) < ε / 2) (i : Fin 3) :
    bondMean b i (gradient ξ i) (Collision.cell b p) = 0 := by
  have hm := bondMean_near (a := b) (i := i) (h := gradient ξ i) (x := Collision.cell b p)
    (c := 0) (ε := 0) fun t ht => by
      rw [h.gradient_zero (k := k) (lt_of_le_of_lt (dist_triangle _ p _) ?_) i, sub_zero, abs_zero]
      have h₁ := position_cell b p
      have h₂ := norm_step i ht
      have h₃ := norm_add_le (position b (Collision.cell b p) - p) (Pi.single i t : Point 2)
      have h₄ : dist (position b (Collision.cell b p) + Pi.single i t) p ≤ b.val + b.val := by
        rw [dist_eq_norm, add_sub_right_comm]
        exact h₃.trans (add_le_add h₁ h₂)
      have h₅ : 0 < b.val := b.property
      linarith
  rw [sub_zero] at hm
  exact abs_nonpos_iff.mp hm

theorem Locked.flat (h : Locked ξ y c ε) (hξ : HasCompactSupport ⇑ξ) {b : Spacing}
    (hb : 4 * b.val < ε) (k : Fin n) (m : Label) :
    Flat (angle b ξ hξ) m (Collision.cell b (y k)) := by
  intro u _ i
  have hb₀ : 0 < b.val := b.property
  have h₁ : dist (position b (Collision.cell b (y k))) (y k) ≤ b.val := by
    rw [dist_eq_norm]
    exact position_cell b (y k)
  have h₂ : dist (position b (Collision.cell b (y k) + Pi.single i 1)) (y k) ≤ b.val + b.val := by
    rw [← position_step, dist_eq_norm, add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add (position_cell b (y k))
      (norm_step i ⟨hb₀.le, le_rfl⟩))
  rw [angle_apply, angle_apply, h k _ (by linarith), h k _ (by linarith)]

/-- One direction of the reading is dominated along the whole sequence. -/
theorem Locked.dominated (h : Locked ξ y c ε) (hε : 0 < ε) (hξ : HasCompactSupport ⇑ξ)
    (hH : IsLimit ν z a H) (ha : Vanishing a) (l : Fin n → Label) (hy : Function.Injective y)
    (i : Fin 3) : ∃ R D : ℝ, 0 ≤ D ∧ ∀ᶠ j in atTop, ∀ p : Point 2,
      |bondMean (a j) i (gradient ξ i) (Collision.cell (a j) p) *
        latticeCorrelation ν (observable z) (a j) (headed i l)
          (Fin.cons (Collision.cell (a j) p) (Collision.cell (a j) ∘ y))| ≤
        (closedBall (0 : Point 2) R).indicator (fun _ => D) p := by
  have hs := gradient_compact hξ i
  obtain ⟨M, hM⟩ := (gradient ξ i).continuous.bounded_above_of_compact_support hs
  obtain ⟨R, hR⟩ := hs.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let P : Set (Point 2) := closedBall 0 (R + 1) ∩ {p | ∀ k, ε / 2 ≤ dist p (y k)}
  have hP : IsCompact P := (isCompact_closedBall _ _).inter_right <| by
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_id.dist continuous_const)
  let A : Set (Config 2 (n + 1)) := (fun p => Fin.cons p y) '' P
  have hc : Continuous fun p : Point 2 => (Fin.cons p y : Config 2 (n + 1)) :=
    continuous_pi fun k => Fin.cases continuous_id (fun j => continuous_const) k
  have hA : IsCompact A := hP.image hc
  have hi : ∀ x ∈ A, Function.Injective x := by
    rintro _ ⟨p, hp, rfl⟩
    refine cons_injective hy fun k hk => ?_
    have := hp.2 k
    rw [hk, dist_self] at this
    linarith
  obtain ⟨B, hB⟩ := hA.exists_bound_of_continuousOn
    ((hH.smooth (headed i l)).continuousOn.mono fun x hx => hi x hx)
  have hu := Metric.tendstoUniformlyOn_iff.mp (hH.uniform ha (headed i l) [] hA hi) 1 one_pos
  have hv (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ j in atTop, (a j).val < δ :=
    (show Tendsto (fun j => (a j).val) atTop (𝓝 0) from ha).eventually (gt_mem_nhds hδ)
  refine ⟨R + 1, M * (|B| + 1), by positivity, ?_⟩
  filter_upwards [hu, hv (1 / 2) one_half_pos, hv (ε / 4) (by positivity)] with j hj h₁ h₂ p
  rw [abs_mul]
  by_cases hn : ‖p‖ ≤ R + 1
  · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hn)]
    by_cases hk : ∀ k, ε / 2 ≤ dist p (y k)
    · have hx : (Fin.cons p y : Config 2 (n + 1)) ∈ A :=
        ⟨p, ⟨mem_closedBall_zero_iff.mpr hn, hk⟩, rfl⟩
      have hd := hj _ hx
      have hb := hB _ hx
      rw [dist_comm, Real.dist_eq, cell_cons] at hd
      change |latticeCorrelation ν (observable z) (a j) (headed i l) _ -
        H (n + 1) (headed i l) _| < 1 at hd
      refine mul_le_mul (bondMean_le hM) ?_ (abs_nonneg _) hM₀
      have h₃ := abs_sub_abs_le_abs_sub (latticeCorrelation ν (observable z) (a j) (headed i l)
        (Fin.cons (Collision.cell (a j) p) (Collision.cell (a j) ∘ y)))
        (H (n + 1) (headed i l) (Fin.cons p y))
      rw [Real.norm_eq_abs] at hb
      linarith [le_abs_self B]
    · push Not at hk
      obtain ⟨k, hk⟩ := hk
      rw [h.mean_zero (by linarith) hk, abs_zero, zero_mul]
      positivity
  · have hf : bondMean (a j) i (gradient ξ i) (Collision.cell (a j) p) = 0 := by
      have h₃ := norm_sub_norm_le p (position (a j) (Collision.cell (a j) p))
      rw [norm_sub_rev] at h₃
      have h₄ := position_cell (a j) p
      have h₅ : R + (a j).val < ‖position (a j) (Collision.cell (a j) p)‖ := by linarith
      rw [bondMean, bondAngle_far (M := R) (fun q hq => hR q hq) h₅, mul_zero]
    rw [hf, abs_zero, zero_mul]
    exact indicator_nonneg (fun _ _ => by positivity) p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly
end
