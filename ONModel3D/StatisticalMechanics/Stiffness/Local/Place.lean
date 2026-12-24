module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Turn
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Angle
import Mathlib.Tactic.Linarith

/-! The angles of finitely many spins as coordinates of the environment. Given the
exterior and the components outside the plane of the two axes, the energy of
the bonds and fields of the window splits into the energies of the two colours
and a part that depends neither on the signs nor on the angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open MeasureTheory
open Mark (Axes)
open Color (amplitude cover covered paint)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β s H : ℝ} {E : Axes N} {e : Spin N} {A : Finset Site}
  {η σ : SpinConfiguration N} {t r : ↥A → ℝ} {x : Site}

/-- Give the spins in a window new angles in the plane of the axes. -/
def place (E : Axes N) (t : ↥A → ℝ) (η : SpinConfiguration N) : SpinConfiguration N :=
  fun x => if h : x ∈ A then E.point (η x) (t ⟨x, h⟩) else η x

theorem place_in (hx : x ∈ A) : place E t η x = E.point (η x) (t ⟨x, hx⟩) := dite_eq_left hx

theorem place_out (hx : x ∉ A) : place E t η x = η x := dite_eq_right hx

theorem p_point (E : Axes N) (u : Spin N) (t : ℝ) :
    ⟪E.p, (E.point u t).val⟫_ℝ = E.radius u.val * Real.cos t := E.p_join _ _ _

theorem q_point (E : Axes N) (u : Spin N) (t : ℝ) :
    ⟪E.q, (E.point u t).val⟫_ℝ = E.radius u.val * Real.sin t := E.q_join _ _ _

theorem base_point (E : Axes N) (u : Spin N) (t : ℝ) :
    E.base (E.point u t).val = E.base u.val := E.base_join _ _ _

theorem radius_point (E : Axes N) (u : Spin N) (t : ℝ) :
    E.radius (E.point u t).val = E.radius u.val := by
  refine (sq_eq_sq₀ (E.radius_nonneg _) (E.radius_nonneg _)).mp ?_
  rw [E.radius_sq, p_point, q_point]
  linear_combination E.radius u.val ^ 2 * Real.cos_sq_add_sin_sq t

theorem point_point (E : Axes N) (u : Spin N) (t r : ℝ) : E.point (E.point u r) t = E.point u t :=
  E.ext_spin (by rw [base_point, base_point, base_point]) (by rw [p_point, p_point, radius_point])
    (by rw [q_point, q_point, radius_point])

theorem place_place (E : Axes N) (t r : ↥A → ℝ) (η : SpinConfiguration N) :
    place E t (place E r η) = place E t η := by
  funext x
  by_cases hx : x ∈ A
  · rw [place_in hx, place_in hx, place_in hx, point_point]
  · rw [place_out hx, place_out hx, place_out hx]

theorem base_place (E : Axes N) (t : ↥A → ℝ) (η : SpinConfiguration N) (x : Site) :
    E.base (place E t η x).val = E.base (η x).val := by
  by_cases hx : x ∈ A
  · rw [place_in hx, base_point]
  · rw [place_out hx]

theorem amplitude_place_out (u : SpinSpace N) (hx : x ∉ A) :
    amplitude u (place E t η) x = amplitude u η x := by
  rw [amplitude, place_out hx, amplitude]

/-- Angles in the first quadrant stay covered. -/
theorem place_covered (ht : t ∈ Mark.quadrant ↥A) (hη : η ∈ covered E) :
    place E t η ∈ covered E := by
  intro x
  by_cases hx : x ∈ A
  · have h := Mark.mem_quadrant.mp ht ⟨x, hx⟩
    rw [place_in hx, p_point, q_point]
    exact ⟨mul_nonneg (E.radius_nonneg _) (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [h.1, Real.pi_pos], h.2⟩),
      mul_nonneg (E.radius_nonneg _) (Real.sin_nonneg_of_mem_Icc
        ⟨h.1, by linarith [h.2, Real.pi_pos]⟩)⟩
  · rw [place_out hx]
    exact hη x

theorem continuous_place (E : Axes N) : Continuous
    fun p : (↥A → ℝ) × SpinConfiguration N => place E p.1 p.2 := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ A
  · simp only [place_in hx]
    exact E.continuous_point_of ((continuous_apply x).comp continuous_snd)
      ((continuous_apply _).comp continuous_fst)
  · simp only [place_out hx]
    exact (continuous_apply x).comp continuous_snd

/-- The energy of both colours in a window with the amplitudes of `η`. -/
def windowEnergy (β s : ℝ) (E : Axes N) (A : Finset Site) (η : SpinConfiguration N)
    (p : Tables) : ℝ :=
  Frozen.energy A (Frozen.bond β (amplitude E.p η)) (Frozen.site s (amplitude E.p η)) p.1 +
    Frozen.energy A (Frozen.bond β (amplitude E.q η)) (Frozen.site s (amplitude E.q η)) p.2

/-- The exponent of the Gibbs weight of a window in a homogeneous field. -/
def exponent (β : ℝ) (e : Spin N) (H : ℝ) (A : Finset Site) (σ : SpinConfiguration N) : ℝ :=
  β * Pressure.energy N (incidentBonds A) σ + H * ∑ x ∈ A, ⟪e.val, (σ x).val⟫_ℝ

/-- The part of the exponent from the components outside the plane. -/
def ground (β : ℝ) (e : Spin N) (H : ℝ) (E : Axes N) (A : Finset Site)
    (σ : SpinConfiguration N) : ℝ :=
  β * ∑ d ∈ incidentBonds A, ⟪E.base (σ d.1).val, E.base (σ (target d)).val⟫_ℝ +
    H * ∑ x ∈ A, ⟪e.val, E.base (σ x).val⟫_ℝ

theorem inner_axes (E : Axes N) (v w : SpinSpace N) : ⟪v, w⟫_ℝ = ⟪E.base v, E.base w⟫_ℝ +
    ⟪E.p, v⟫_ℝ * ⟪E.p, w⟫_ℝ + ⟪E.q, v⟫_ℝ * ⟪E.q, w⟫_ℝ := by
  have h1 : ⟪E.base v, E.p⟫_ℝ = 0 := (real_inner_comm _ _).trans (E.p_base v)
  have h2 : ⟪E.base v, E.q⟫_ℝ = 0 := (real_inner_comm _ _).trans (E.q_base v)
  conv_lhs => rw [← E.join_self v, ← E.join_self w]
  simp only [Axes.join, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, E.p_base, E.q_base, h1, h2, E.inner_p, E.inner_q, E.orthogonal,
    E.inner_qp]
  ring

/-- The exponent in the coordinates of the two axes. -/
theorem exponent_paint (hsp : H * ⟪e.val, E.p⟫_ℝ = s) (hsq : H * ⟪e.val, E.q⟫_ℝ = s)
    (σ : SpinConfiguration N) (p : Tables) :
    exponent β e H A (paint E p.1 p.2 (cover E σ)) =
      windowEnergy β s E A σ p + ground β e H E A σ := by
  have hp (x : Site) : ⟪E.p, (paint E p.1 p.2 (cover E σ) x).val⟫_ℝ =
      amplitude E.p σ x * sign (p.1 x) := by
    rw [mul_comm]
    exact (Color.p_tint E _ _ _).trans (congrArg _ (Color.p_fold E _))
  have hq (x : Site) : ⟪E.q, (paint E p.1 p.2 (cover E σ) x).val⟫_ℝ =
      amplitude E.q σ x * sign (p.2 x) := by
    rw [mul_comm]
    exact (Color.q_tint E _ _ _).trans (congrArg _ (Color.q_fold E _))
  have h1 (d : LatticeBond) : bondValue N d (paint E p.1 p.2 (cover E σ)) =
      ⟪E.base (σ d.1).val, E.base (σ (target d)).val⟫_ℝ +
        amplitude E.p σ d.1 * amplitude E.p σ (target d) * (sign (p.1 d.1) * sign (p.1 (target d))) +
        amplitude E.q σ d.1 * amplitude E.q σ (target d) *
          (sign (p.2 d.1) * sign (p.2 (target d))) := by
    rw [bondValue_apply, inner_axes E, Color.base_paint, Color.base_paint, hp, hp, hq, hq]
    ring
  have h2 (x : Site) : H * ⟪e.val, (paint E p.1 p.2 (cover E σ) x).val⟫_ℝ =
      H * ⟪e.val, E.base (σ x).val⟫_ℝ + s * amplitude E.p σ x * sign (p.1 x) +
        s * amplitude E.q σ x * sign (p.2 x) := by
    have h3 : ⟪e.val, E.base (σ x).val⟫_ℝ = ⟪E.base e.val, E.base (σ x).val⟫_ℝ := by
      rw [inner_axes E, E.p_base, E.q_base]
      have h4 : E.base (E.base (σ x).val) = E.base (σ x).val := by
        rw [Axes.base, E.p_base, E.q_base]
        simp
      rw [h4]
      ring
    rw [inner_axes E, Color.base_paint, hp, hq, h3]
    rw [real_inner_comm] at hsp hsq
    linear_combination amplitude E.p σ x * sign (p.1 x) * hsp +
      amplitude E.q σ x * sign (p.2 x) * hsq
  rw [exponent, Pressure.energy_apply, Finset.mul_sum, Finset.mul_sum]
  simp only [h1, h2, windowEnergy, ground, Frozen.energy, Frozen.bond, Frozen.site, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  have h5 (a : Site → ℝ) (ω : Site → Bool) : ∑ d ∈ incidentBonds A,
      β * (a d.1 * a (target d) * (sign (ω d.1) * sign (ω (target d)))) =
        ∑ d ∈ incidentBonds A, β * (a d.1 * a (target d)) *
          (sign (ω d.1) * sign (ω (target d))) :=
    Finset.sum_congr rfl fun d _ => by ring
  rw [h5, h5]
  ring

theorem ground_place (β : ℝ) (e : Spin N) (H : ℝ) (E : Axes N) (t : ↥A → ℝ)
    (σ : SpinConfiguration N) : ground β e H E A (place E t σ) = ground β e H E A σ := by
  simp only [ground, base_place]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
