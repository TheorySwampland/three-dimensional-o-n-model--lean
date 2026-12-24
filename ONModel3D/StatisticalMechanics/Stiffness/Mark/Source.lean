module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Gibbs

/-! The source identities of continuity/scalar-variance/transport.md, (2)–(4),
for the full Gibbs mean. If all fields are parallel to one direction in the
plane of the axes, a local change of the orthogonal coordinate is transported by
the angles with a speed between zero and the product of the two mean signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function MeasureTheory
open LeeYang (prior mean partition)
open FixedCenter.Large.Wick (signed energy)
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {H : V → SpinSpace N}
  {h f : V → ℝ} {α : ℝ}

/-- For two parallel fields the readings of a part of one field may be moved to
the full field. This is the symmetry of the marked kernel. -/
theorem sum_marked_field (hJ : ∀ x y, J x y = J y x) {ℓ r : V → ℝ} {c s : ℝ}
    (hℓ : ∀ j, ℓ j = h j * c) (hr : ∀ j, r j = h j * s) (f a : V → ℝ) :
    ∑ i, a i * marked J ℓ (fun j => ℓ j * f j) i a * r i =
      ∑ i, h i * f i * s * (a i * marked J ℓ ℓ i a) := by
  have hk (d e : V → ℝ) : ∑ i, a i * marked J ℓ d i a * e i =
      ∑ i, a i * marked J ℓ e i a * d i := by
    have q (d : V → ℝ) (i : V) : a i * marked J ℓ d i a =
        mass J ℓ a * ∑ j, kernel J ℓ a i j * d j := by
      rw [sum_kernel, reading]
      have := (mass_pos (J := J) (ℓ := ℓ) a).ne'
      field_simp
    simp only [q, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [kernel_symm hJ]
    ring
  have q3 (i : V) : marked J ℓ r i a = s * marked J ℓ h i a := by
    rw [show r = fun j => s * h j from funext fun j => by rw [hr, mul_comm], marked_const_mul]
  have q4 (i : V) : marked J ℓ ℓ i a = c * marked J ℓ h i a := by
    rw [← marked_const_mul]
    exact congrArg (fun d => marked J ℓ d i a) (funext fun j => by rw [hℓ, mul_comm])
  rw [hk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [q3, q4, hℓ]
  ring

namespace Axes

variable (E : Axes N)

/-- The kernel `K¹` in the coordinates of the axes. -/
def kernel₁ (J : V → V → ℝ) (H : V → SpinSpace N) (u : V → Spin N) (t : V → ℝ) (i j : V) : ℝ :=
  kernel J (along E.p H) (first (E.radii u) t) i j

/-- The kernel `K²` in the coordinates of the axes. -/
def kernel₂ (J : V → V → ℝ) (H : V → SpinSpace N) (u : V → Spin N) (t : V → ℝ) (i j : V) : ℝ :=
  kernel J (along E.q H) (second (E.radii u) t) i j

/-- The marked mean `M_i[d]` in the coordinates of the axes. -/
def reading₁ (J : V → V → ℝ) (H : V → SpinSpace N) (d : V → ℝ) (u : V → Spin N) (t : V → ℝ)
    (i : V) : ℝ := reading J (along E.p H) d (first (E.radii u) t) i

/-- The marked mean `N_i[e]` in the coordinates of the axes. -/
def reading₂ (J : V → V → ℝ) (H : V → SpinSpace N) (e : V → ℝ) (u : V → Spin N) (t : V → ℝ)
    (i : V) : ℝ := reading J (along E.q H) e (second (E.radii u) t) i

/-- The divergence identity (2) for the Gibbs mean. The arrays may depend on
the orthogonal components. -/
theorem chartMean_transport (hJ : ∀ x y, J x y = J y x) {F : (V → Spin N) → (V → ℝ) → ℝ}
    {F' : (V → Spin N) → V → (V → ℝ) → ℝ} (hF : ∀ u, Smooth (F u) (F' u))
    (d e : (V → Spin N) → V → ℝ) :
    E.chartMean J H (fun u t _ _ =>
        ∑ i, E.reading₁ J H (d u) u t i * E.reading₂ J H (e u) u t i * F' u i t) =
      E.chartMean J H fun u t _ _ =>
        F u t * ∑ i, ∑ j, d u i * (E.kernel₂ J H u t i j - E.kernel₁ J H u t i j) * e u j := by
  rw [chartMean_angle, chartMean_angle]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => congrArg _ ?_)
  exact transport hJ (hF u)

/-- The unit axis in the plane orthogonal to the direction `(cos α, sin α)`. -/
def tilt (α : ℝ) : SpinSpace N := -Real.sin α • E.p + Real.cos α • E.q

theorem tilt_inner (α : ℝ) (v : SpinSpace N) :
    ⟪E.tilt α, v⟫_ℝ = -Real.sin α * ⟪E.p, v⟫_ℝ + Real.cos α * ⟪E.q, v⟫_ℝ := by
  simp only [tilt, inner_add_left, real_inner_smul_left]

theorem norm_tilt (α : ℝ) : ‖E.tilt α‖ = 1 := by
  have h : ‖E.tilt α‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, tilt_inner]
    simp only [tilt, inner_add_right, real_inner_smul_right, E.inner_p, E.inner_q, E.orthogonal,
      E.inner_qp]
    linear_combination Real.sin_sq_add_cos_sq α
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- All fields have the direction `(cos α, sin α)` in the plane of the axes. The
components outside the plane are arbitrary. -/
def Parallel (H : V → SpinSpace N) (h : V → ℝ) (α : ℝ) : Prop :=
  ∀ i, along E.p H i = h i * Real.cos α ∧ along E.q H i = h i * Real.sin α

variable {E}

omit [Fintype V] [DecidableEq V] in
theorem Parallel.orthogonal (hH : E.Parallel H h α) (i : V) : ⟪H i, E.tilt α⟫_ℝ = 0 := by
  have h1 := (hH i).1
  have h2 := (hH i).2
  simp only [along] at h1 h2
  rw [real_inner_comm, tilt_inner, h1, h2]
  ring

variable (E)

/-- The sign averages of the orthogonal coordinate. -/
theorem signAverage_tilt (hJ : ∀ x y, J x y = J y x) (c : V → ℝ) (u : V → Spin N) (t : V → ℝ) :
    signAverage (fun s z => (∑ j, c j * along (E.tilt α) (vectors (E.sample u t s z)) j) *
        Real.exp (spinAction J H (E.sample u t s z))) =
      E.outer J H u * ∑ j, c j * (Real.cos α * (second (E.radii u) t j *
          marked J (along E.q H) (along E.q H) j (second (E.radii u) t) *
            mass J (along E.p H) (first (E.radii u) t)) -
        Real.sin α * (first (E.radii u) t j *
          marked J (along E.p H) (along E.p H) j (first (E.radii u) t) *
            mass J (along E.q H) (second (E.radii u) t))) := by
  let a := first (E.radii u) t
  let b := second (E.radii u) t
  let w (s z : V → ℤˣ) : ℝ := Real.exp (spinAction J H (E.sample u t s z))
  have h1 (s z : V → ℤˣ) (j : V) : along (E.tilt α) (vectors (E.sample u t s z)) j =
      -Real.sin α * (((s j : ℤ) : ℝ) * a j) + Real.cos α * (((z j : ℤ) : ℝ) * b j) := by
    have e1 := congrFun (E.along_p_sample u t s z) j
    have e2 := congrFun (E.along_q_sample u t s z) j
    simp only [along, signed] at e1 e2
    rw [along, tilt_inner, e1, e2]
  have h2 (S : Finset V) : signAverage (fun s z =>
      (∑ j ∈ S, c j * along (E.tilt α) (vectors (E.sample u t s z)) j) * w s z) =
        ∑ j ∈ S, (c j * (-Real.sin α * a j) * signAverage (fun s z => ((s j : ℤ) : ℝ) * 1 * w s z) +
          c j * (Real.cos α * b j) * signAverage fun s z => 1 * ((z j : ℤ) : ℝ) * w s z) := by
    induction S using Finset.induction_on with
    | empty => simp [signAverage]
    | insert k S hk ih =>
      rw [Finset.sum_insert hk, ← ih, ← signAverage_const_mul, ← signAverage_const_mul,
        ← signAverage_add, ← signAverage_add]
      refine signAverage_congr fun s z => ?_
      rw [Finset.sum_insert hk, h1]
      ring
  rw [h2 Finset.univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 := E.signAverage_mul (J := J) (H := H) u t (fun s => ((s j : ℤ) : ℝ)) fun _ => 1
  have e2 := E.signAverage_mul (J := J) (H := H) u t (fun _ => 1) fun z => ((z j : ℤ) : ℝ)
  rw [← marked_own hJ] at e1 e2
  rw [show signAverage (fun s z => ((s j : ℤ) : ℝ) * 1 * w s z) = _ from e1,
    show signAverage (fun s z => 1 * ((z j : ℤ) : ℝ) * w s z) = _ from e2]
  simp only [a, b, mass]
  ring

/-- A flow through the angles read from two marked functions. -/
theorem chartMean_flow (hJ : ∀ x y, J x y = J y x) {F : (V → Spin N) → (V → ℝ) → ℝ}
    {F' : (V → Spin N) → V → (V → ℝ) → ℝ} (hF : ∀ u, Smooth (F u) (F' u)) (d e c : V → ℝ)
    (h : ∀ a b : V → ℝ, ∑ i, (d i * mass J (along E.p H) a * (b i * marked J (along E.q H) e i b) -
        a i * marked J (along E.p H) d i a * (e i * mass J (along E.q H) b)) =
      ∑ i, c i * (Real.cos α * (b i * marked J (along E.q H) (along E.q H) i b *
        mass J (along E.p H) a) - Real.sin α * (a i * marked J (along E.p H) (along E.p H) i a *
          mass J (along E.q H) b))) :
    E.chartMean J H (fun u t s z =>
        F u t * ∑ j, c j * along (E.tilt α) (vectors (E.sample u t s z)) j) =
      E.chartMean J H fun u t _ _ =>
        ∑ i, E.reading₁ J H d u t i * E.reading₂ J H e u t i * F' u i t := by
  rw [chartMean_angle, chartMean]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  have h1 := integral_flow (ℓ := along E.p H) (r := along E.q H) (ρ := E.radii u)
    (d := d) (e := e) hJ (hF u)
  have h2 : ∫ t, (∑ i, E.reading₁ J H d u t i * E.reading₂ J H e u t i * F' u i t) *
        angleWeight J (along E.p H) (along E.q H) (E.radii u) t ∂angles V =
      ∫ t, ∑ i, flow J (along E.p H) (along E.q H) d e (E.radii u) i t * F' u i t ∂angles V := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [Finset.sum_mul, flow, reading₁, reading₂, reading, angleWeight]
    refine Finset.sum_congr rfl fun i _ => ?_
    have q1 := (mass_pos (J := J) (ℓ := along E.p H) (first (E.radii u) t)).ne'
    have q2 := (mass_pos (J := J) (ℓ := along E.q H) (second (E.radii u) t)).ne'
    field_simp
  rw [h2, h1, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [mul_assoc (F u t)]
  rw [signAverage_const_mul, E.signAverage_tilt (H := H) (α := α) hJ c u t, h]
  ring

/-- The identity (3) with the local field on the first axis. -/
theorem source_identity (hJ : ∀ x y, J x y = J y x) (hH : E.Parallel H h α)
    {F : (V → Spin N) → (V → ℝ) → ℝ} {F' : (V → Spin N) → V → (V → ℝ) → ℝ}
    (hF : ∀ u, Smooth (F u) (F' u)) (f : V → ℝ) :
    E.chartMean J H (fun u t s z =>
        F u t * ∑ j, h j * f j * along (E.tilt α) (vectors (E.sample u t s z)) j) =
      E.chartMean J H fun u t _ _ => ∑ i, E.reading₁ J H (fun j => along E.p H j * f j) u t i *
        E.reading₂ J H (along E.q H) u t i * F' u i t := by
  refine E.chartMean_flow hJ hF _ _ _ fun a b => ?_
  have h4 := sum_marked_field hJ (fun j => (hH j).1) (fun j => (hH j).2) f a
  have q1 : ∑ i, a i * marked J (along E.p H) (fun j => along E.p H j * f j) i a *
      (along E.q H i * mass J (along E.q H) b) = mass J (along E.q H) b *
        ∑ i, a i * marked J (along E.p H) (fun j => along E.p H j * f j) i a * along E.q H i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_sub_distrib, q1, h4, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [(hH i).1]; ring

/-- The identity (3) with the local field on the second axis. -/
theorem source_identity' (hJ : ∀ x y, J x y = J y x) (hH : E.Parallel H h α)
    {F : (V → Spin N) → (V → ℝ) → ℝ} {F' : (V → Spin N) → V → (V → ℝ) → ℝ}
    (hF : ∀ u, Smooth (F u) (F' u)) (f : V → ℝ) :
    E.chartMean J H (fun u t s z =>
        F u t * ∑ j, h j * f j * along (E.tilt α) (vectors (E.sample u t s z)) j) =
      E.chartMean J H fun u t _ _ => ∑ i, E.reading₁ J H (along E.p H) u t i *
        E.reading₂ J H (fun j => along E.q H j * f j) u t i * F' u i t := by
  refine E.chartMean_flow hJ hF _ _ _ fun a b => ?_
  have h4 := sum_marked_field hJ (fun j => (hH j).2) (fun j => (hH j).1) f b
  have q1 : ∑ i, along E.p H i * mass J (along E.p H) a *
      (b i * marked J (along E.q H) (fun j => along E.q H j * f j) i b) = mass J (along E.p H) a *
        ∑ i, b i * marked J (along E.q H) (fun j => along E.q H j * f j) i b * along E.p H i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_sub_distrib, q1, h4, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [(hH i).2]; ring

end Axes

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
