module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Environment
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Speed
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Score
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The transport of a source on a finite graph as an identity for the spins. The
test is a smooth function of the spins without the signs of both colours, and
all fields have the same component on the two axes,
continuity/scalar-variance/transport.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Function MeasureTheory Set
open LeeYang (prior mean partition)
open FixedCenter.Large.Wick (signed)
open Mark (Axes vectors first second reading quadrant angles spinAction)
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ+} {E : Axes N} {J : V → V → ℝ}
  {H : V → SpinSpace N} {G : (V → Spin N) → ℝ} {D : V → (V → Spin N) → ℝ} {r : ℝ}

/-- Forget the signs of both colours on a finite graph. -/
def folds (E : Axes N) (σ : V → Spin N) : V → Spin N := fun i => E.fold (σ i)

/-- The spins with nonnegative coordinates on both axes. -/
def foldedSet (V : Type*) (E : Axes N) : Set (V → Spin N) :=
  {η | ∀ i, 0 ≤ ⟪E.p, (η i).val⟫_ℝ ∧ 0 ≤ ⟪E.q, (η i).val⟫_ℝ}

/-- A smooth function on a finite graph with quadrant derivatives. -/
structure IsSmoothGraph (E : Axes N) (G : (V → Spin N) → ℝ) (D : V → (V → Spin N) → ℝ) : Prop where
  continuous : ContinuousOn G (foldedSet V E)
  continuous_deriv : ∀ i, ContinuousOn (D i) (foldedSet V E)
  deriv : ∀ i, ∀ η ∈ foldedSet V E, 0 < ⟪E.p, (η i).val⟫_ℝ → 0 < ⟪E.q, (η i).val⟫_ℝ →
    HasDerivAt (fun θ => G (update η i (swirl E θ (η i)))) (D i η) 0

omit [Fintype V] [DecidableEq V] in
theorem folds_mem (E : Axes N) (σ : V → Spin N) : folds E σ ∈ foldedSet V E := fun i =>
  ⟨(abs_nonneg _).trans_eq (p_fold E (σ i)).symm, (abs_nonneg _).trans_eq (q_fold E (σ i)).symm⟩

omit [Fintype V] [DecidableEq V] in
theorem continuous_folds (E : Axes N) : Continuous (folds (V := V) E) :=
  continuous_pi fun i => E.continuous_fold.comp (continuous_apply i)

omit [Fintype V] [DecidableEq V] in
theorem p_points (u : V → Spin N) (t : V → ℝ) (i : V) :
    ⟪E.p, (E.points u t i).val⟫_ℝ = first (E.radii u) t i := E.p_join _ _ _

omit [Fintype V] [DecidableEq V] in
theorem q_points (u : V → Spin N) (t : V → ℝ) (i : V) :
    ⟪E.q, (E.points u t i).val⟫_ℝ = second (E.radii u) t i := E.q_join _ _ _

omit [Fintype V] [DecidableEq V] in
theorem points_mem (u : V → Spin N) {t : V → ℝ} (ht : t ∈ quadrant V) :
    E.points u t ∈ foldedSet V E := fun i =>
  ⟨(E.first_nonneg u ht i).trans_eq (p_points u t i).symm,
    (E.second_nonneg u ht i).trans_eq (q_points u t i).symm⟩

omit [Fintype V] [DecidableEq V] in
theorem abs_signed (s : V → ℤˣ) (a : V → ℝ) (i : V) : |signed s a i| = |a i| := by
  rw [signed, abs_mul]
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]

omit [Fintype V] [DecidableEq V] in
theorem abs_p_sample (u : V → Spin N) {t : V → ℝ} (ht : t ∈ quadrant V) (s z : V → ℤˣ) :
    (fun i => |Mark.along E.p (vectors (E.sample u t s z)) i|) = first (E.radii u) t := by
  funext i
  rw [E.along_p_sample, abs_signed, abs_of_nonneg (E.first_nonneg u ht i)]

omit [Fintype V] [DecidableEq V] in
theorem abs_q_sample (u : V → Spin N) {t : V → ℝ} (ht : t ∈ quadrant V) (s z : V → ℤˣ) :
    (fun i => |Mark.along E.q (vectors (E.sample u t s z)) i|) = second (E.radii u) t := by
  funext i
  rw [E.along_q_sample, abs_signed, abs_of_nonneg (E.second_nonneg u ht i)]

omit [Fintype V] [DecidableEq V] in
theorem folds_sample (u : V → Spin N) {t : V → ℝ} (ht : t ∈ quadrant V) (s z : V → ℤˣ) :
    folds E (E.sample u t s z) = E.points u t := by
  funext i
  refine E.ext_spin ?_ ?_ ?_
  · exact (base_fold E _).trans ((E.base_sample u t s z i).trans (E.base_join _ _ _).symm)
  · exact (p_fold E _).trans ((congrFun (abs_p_sample u ht s z) i).trans (p_points u t i).symm)
  · exact (q_fold E _).trans ((congrFun (abs_q_sample u ht s z) i).trans (q_points u t i).symm)

omit [Fintype V] in
theorem points_update (u : V → Spin N) (t : V → ℝ) (i : V) (x : ℝ) :
    E.points u (update t i x) = update (E.points u t) i (swirl E (x - t i) (E.points u t i)) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [update_self]
    refine E.ext_spin ?_ ?_ ?_
    · exact (E.base_join _ _ _).trans ((E.base_join _ _ _).trans (E.base_join _ _ _)).symm
    · rw [p_points, Local.p_swirl, p_points, q_points, first, second, first, update_self,
        show x = (x - t j) + t j by ring, Real.cos_add]
      ring_nf
    · rw [q_points, Local.q_swirl, p_points, q_points, first, second, second, update_self,
        show x = (x - t j) + t j by ring, Real.sin_add]
      ring_nf
  · rw [update_of_ne hj, Axes.points, Axes.points, update_of_ne hj]

omit [Fintype V] in
/-- The quadrant derivatives in the angles. At a vanishing radius the angle has
no effect. -/
theorem IsSmoothGraph.smooth (h : IsSmoothGraph E G D) (u : V → Spin N) :
    Mark.Smooth (fun t => G (E.points u t))
      (fun i t => if E.radii u i = 0 then 0 else D i (E.points u t)) := by
  have hc : Continuous fun t : V → ℝ => E.points u t := continuous_pi fun i =>
    E.continuous_point_of continuous_const (continuous_apply i)
  refine ⟨h.continuous.comp hc.continuousOn fun t ht => points_mem u ht, fun i => ?_,
    fun i t ht hi => ?_⟩
  · split_ifs
    · exact continuousOn_const
    · exact (h.continuous_deriv i).comp hc.continuousOn fun t ht => points_mem u ht
  · split_ifs with h0
    · have h1 (x : ℝ) : E.points u (update t i x) = E.points u t := by
        rw [points_update]
        refine (update_eq_iff).mpr ⟨?_, fun _ _ => rfl⟩
        refine E.ext_spin (E.base_join _ _ _) ?_ ?_
        · rw [Local.p_swirl, p_points, q_points, first, second, h0]
          ring
        · rw [Local.q_swirl, p_points, q_points, first, second, h0]
          ring
      simp only [h1]
      exact hasDerivAt_const _ _
    · have hr : 0 < E.radii u i := lt_of_le_of_ne (E.radii_nonneg u i) (Ne.symm h0)
      have h2 := h.deriv i (E.points u t) (points_mem u ht)
        (by
          rw [p_points]
          exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith [hi.1, Real.pi_pos], hi.2⟩))
        (by
          rw [q_points]
          exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hi.1 (by linarith [hi.2, Real.pi_pos])))
      simp only [points_update]
      rw [← sub_self (t i)] at h2
      exact HasDerivAt.comp_sub_const (t i) (t i) h2

/-- The mean of a continuous function in the coordinates of the axes. -/
theorem mean_eq_chart {Ψ : (V → Spin N) → ℝ} (hΨ : Continuous Ψ)
    {F : (V → Spin N) → (V → ℝ) → (V → ℤˣ) → (V → ℤˣ) → ℝ}
    (h : ∀ u, ∀ t ∈ quadrant V, ∀ s z, Ψ (E.sample u t s z) = F u t s z) :
    mean (spinAction J H) Ψ = E.chartMean J H F := by
  rw [← E.chartMean_sample hΨ]
  refine E.chartMean_congr fun u => integral_congr_ae ?_
  filter_upwards [Mark.ae_quadrant (V := V)] with t ht
  exact Axes.signAverage_congr fun s z => by rw [h u t ht s z]

omit [Fintype V] [DecidableEq V] in
theorem continuous_abs_along (p : SpinSpace N) :
    Continuous fun σ : V → Spin N => fun i => |Mark.along p (vectors σ) i| :=
  continuous_pi fun i => ((continuous_apply i).comp
    ((Mark.continuous_along p).comp Mark.continuous_vectors)).abs

/-- The transport of a source d for fields with equal components r on both axes. -/
theorem mean_transport (hJ : ∀ x y, J x y = J y x) (hr : 0 < r)
    (hH : ∀ i, Mark.along E.p H i = r ∧ Mark.along E.q H i = r) (hG : IsSmoothGraph E G D) (d : V → ℝ) :
    mean (spinAction J H) (fun σ => G (folds E σ) * ∑ j, d j * ⟪E.q - E.p, (σ j).val⟫_ℝ) =
      mean (spinAction J H) fun σ => ∑ i,
        reading J (Mark.along E.p H) d (fun j => |Mark.along E.p (vectors σ) j|) i *
          reading J (Mark.along E.q H) (Mark.along E.q H) (fun j => |Mark.along E.q (vectors σ) j|) i *
            D i (folds E σ) := by
  let α := Real.pi / 4
  let h : V → ℝ := fun _ => r * Real.sqrt 2
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hpar : E.Parallel H h α := fun i => by
    simp only [h, α, Real.cos_pi_div_four, Real.sin_pi_div_four, (hH i).1, (hH i).2]
    constructor <;> linear_combination (-r / 2) * h2
  have hcf : Continuous fun σ : V → Spin N => G (folds E σ) :=
    hG.continuous.comp_continuous (continuous_folds E) (folds_mem E)
  have hs (j : V) : Continuous fun σ : V → Spin N => (σ j).val :=
    continuous_subtypeVal.comp (continuous_apply j)
  have hid := E.source_identity hJ hpar (fun u => hG.smooth u) fun j => d j / r
  have hsrc : (fun j => Mark.along E.p H j * (d j / r)) = d := by
    funext j
    rw [(hH j).1]
    field_simp
  rw [hsrc] at hid
  have hsum : Continuous fun σ : V → Spin N => ∑ j, d j * ⟪E.q - E.p, (σ j).val⟫_ℝ :=
    continuous_finsetSum _ fun j _ => continuous_const.mul
      (continuous_const.inner (𝕜 := ℝ) (hs j))
  have hleft : Continuous fun σ : V → Spin N =>
      G (folds E σ) * ∑ j, d j * ⟪E.q - E.p, (σ j).val⟫_ℝ := hcf.mul hsum
  refine (mean_eq_chart (E := E) hleft fun u t ht s z => ?_).trans (hid.trans
      (mean_eq_chart (E := E) ?_ fun u t ht s z => ?_).symm)
  · rw [folds_sample u ht]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [Mark.along, E.tilt_inner, inner_sub_left]
    simp only [h, α, Real.cos_pi_div_four, Real.sin_pi_div_four, vectors]
    have hr' := hr.ne'
    field_simp
    linear_combination (-(d j) * (⟪E.q, (E.sample u t s z j).val⟫_ℝ -
      ⟪E.p, (E.sample u t s z j).val⟫_ℝ)) * h2
  · exact continuous_finsetSum _ fun i _ =>
      (((Mark.continuous_reading i).comp (continuous_abs_along E.p)).mul
        ((Mark.continuous_reading i).comp (continuous_abs_along E.q))).mul
          ((hG.continuous_deriv i).comp_continuous (continuous_folds E) (folds_mem E))
  · rw [abs_p_sample u ht, abs_q_sample u ht, folds_sample u ht]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Axes.reading₁, Axes.reading₂]
    split_ifs with h0
    · have h1 : reading J (Mark.along E.p H) d (first (E.radii u) t) i = 0 := by
        rw [reading, Mark.marked_zero (by rw [first, h0, zero_mul]), zero_div]
      rw [h1]
      ring
    · rfl

/-- The mean of a coordinate through the mean signs at the absolute coordinates. -/
theorem mean_coordinate_q (i : V) (hJ : ∀ x y, J x y = J y x) :
    mean (spinAction J H) (fun σ => ⟪E.q, (σ i).val⟫_ℝ) =
      mean (spinAction J H) fun σ => |Mark.along E.q (vectors σ) i| *
        reading J (Mark.along E.q H) (Mark.along E.q H) (fun j => |Mark.along E.q (vectors σ) j|) i := by
  have hs : Continuous fun σ : V → Spin N => ⟪E.q, (σ i).val⟫_ℝ :=
    continuous_const.inner (𝕜 := ℝ) (continuous_subtypeVal.comp (continuous_apply i))
  have hp : Continuous fun σ : V → Spin N => |Mark.along E.q (vectors σ) i| *
      reading J (Mark.along E.q H) (Mark.along E.q H) (fun j => |Mark.along E.q (vectors σ) j|) i :=
    hs.abs.mul ((Mark.continuous_reading i).comp (continuous_abs_along E.q))
  rw [mean_eq_chart (E := E) hs (F := fun u t s z => ((z i : ℤ) : ℝ) * second (E.radii u) t i)
      fun u t _ s z => congrFun (E.along_q_sample u t s z) i,
    mean_eq_chart (E := E) hp
      (F := fun u t _ _ => second (E.radii u) t i *
        reading J (Mark.along E.q H) (Mark.along E.q H) (second (E.radii u) t) i) fun u t ht s z => by
          have h1 := congrFun (abs_q_sample (E := E) u ht s z) i
          rw [abs_q_sample u ht]
          exact congrArg (· * _) h1]
  refine E.chartMean_congr fun u => integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have h1 := E.signAverage_mul (J := J) (H := H) u t (fun _ => 1) fun z => ((z i : ℤ) : ℝ)
  have h2 := E.signAverage_mul (J := J) (H := H) u t (fun _ => 1) fun _ => 1
  simp only [one_mul] at h1 h2
  have e1 : Axes.signAverage (fun s z => ((z i : ℤ) : ℝ) * second (E.radii u) t i *
      Real.exp (spinAction J H (E.sample u t s z))) = second (E.radii u) t i *
        Axes.signAverage fun s z => ((z i : ℤ) : ℝ) * Real.exp (spinAction J H (E.sample u t s z)) := by
    rw [← Axes.signAverage_const_mul]
    exact Axes.signAverage_congr fun s z => by ring
  simp only
  rw [e1, h1, Axes.signAverage_const_mul, h2, Mark.reading_own hJ, Mark.signMean, Mark.mass]
  have := (Mark.mass_pos (J := J) (ℓ := Mark.along E.q H) (second (E.radii u) t)).ne'
  rw [Mark.mass] at this
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
