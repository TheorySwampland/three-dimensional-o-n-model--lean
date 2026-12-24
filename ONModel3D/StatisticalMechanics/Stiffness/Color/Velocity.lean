module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Level
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Kernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! The velocity of a source in infinite volume and in regions with free boundary.
It is bounded by the source, and the velocities of the free regions converge,
continuity/scalar-variance/transport.md (3) and potential.md, section 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory
open ExternalField (freeLaw)
open Frozen (IsSelectedState)
open Mark (Axes reading)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β H s : ℝ} {e f : Spin N} {E : Axes N}
  {ν : ProbabilityMeasure (SpinConfiguration N)}
  {l : Filter (ℝ × Finset Site)} {Λ Q : Finset Site} {d a : Site → ℝ} {x : Site}

section Bound

theorem mul_marked (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (Q : Finset Site) (d : Site → ℝ)
    (x : Site) : a x * marked β s a Q d x = ∑ y ∈ Q, kernel β s a x y * d y := by
  rcases (ha x).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    refine (Finset.sum_eq_zero fun y _ => ?_).symm
    have h1 := kernel_le_mul hβ hs ha x y
    rw [← h0, zero_mul] at h1
    rw [le_antisymm h1 (kernel_nonneg hβ hs ha x y), zero_mul]
  · have h1 := h0.ne'
    rw [marked]
    field_simp

/-- The marked means are bounded by the source. -/
theorem abs_marked_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1)
    (Q : Finset Site) (d : Site → ℝ) (x : Site) : |marked β s a Q d x| ≤ ∑ y ∈ Q, |d y| := by
  have hc (x : Site) : 0 ≤ a x := (ha x).1
  rcases (hc x).eq_or_lt with h0 | h0
  · rw [marked, ← h0, div_zero, abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · refine le_of_mul_le_mul_left ?_ h0
    rw [← abs_of_pos h0, ← abs_mul, abs_of_pos h0, mul_marked hβ hs hc, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (kernel_nonneg hβ hs hc x y)]
    exact mul_le_mul_of_nonneg_right ((kernel_le_mul hβ hs hc x y).trans
      (mul_le_of_le_one_right (hc x) (ha y).2)) (abs_nonneg _)

theorem abs_velocity_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (E : Axes N) (Q : Finset Site) (d : Site → ℝ)
    (x : Site) (σ : SpinConfiguration N) : |velocity β s E Q d x σ| ≤ ∑ y ∈ Q, |d y| := by
  rw [velocity, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_magnet_le_one _ _ _ _)).trans
    (abs_marked_le hβ hs (amplitude_mem (Local.axisP E) σ) Q d x)

theorem measurable_velocity (hβ : 0 ≤ β) (hs : 0 ≤ s) (E : Axes N) (Q : Finset Site)
    (d : Site → ℝ) (x : Site) : Measurable (velocity (N := N) β s E Q d x) :=
  ((Finset.measurable_fun_sum _ fun y _ => (measurable_kernel hβ hs
    (fun σ => amplitude_nonneg E.p σ) (continuous_amplitude E.p).measurable x y).mul_const _).div
      (measurable_amplitude (Local.axisP E) x)).mul (measurable_magnet hβ s (Local.axisQ E) x)

theorem velocity_cover (β s : ℝ) (E : Axes N) (Q : Finset Site) (d : Site → ℝ) (x : Site)
    (σ : SpinConfiguration N) : velocity β s E Q d x (cover E σ) = velocity β s E Q d x σ := by
  rw [velocity, velocity, amplitude_p_cover, amplitude_q_cover]

end Bound

section Free

/-- The velocity of a source in a region with free boundary. -/
def freeVelocity (β s : ℝ) (E : Axes N) (Q : Finset Site) (d : Site → ℝ) (Λ : Finset Site)
    (x : Site) (σ : SpinConfiguration N) : ℝ :=
  if hx : x ∈ Λ then freeReading β s Λ (confine Q d) (amplitude E.p σ) ⟨x, hx⟩ *
    freeReading β s Λ (fun _ => s) (amplitude E.q σ) ⟨x, hx⟩ else 0

theorem freeVelocity_in (β s : ℝ) (E : Axes N) (Q : Finset Site) (d : Site → ℝ) (i : ↥Λ)
    (σ : SpinConfiguration N) : freeVelocity β s E Q d Λ i σ =
      freeReading β s Λ (confine Q d) (amplitude E.p σ) i *
        freeReading β s Λ (fun _ => s) (amplitude E.q σ) i := dite_eq_left i.property

theorem continuous_freeVelocity (β s : ℝ) (E : Axes N) (Q : Finset Site) (d : Site → ℝ)
    (Λ : Finset Site) (x : Site) : Continuous (freeVelocity (N := N) β s E Q d Λ x) := by
  have h (d : Site → ℝ) (v : SpinSpace N) (i : ↥Λ) : Continuous
      fun σ : SpinConfiguration N => freeReading β s Λ d (amplitude v σ) i :=
    (Mark.continuous_reading i).comp (continuous_pi fun j => continuous_amplitude_at v j.val)
  unfold freeVelocity
  split_ifs with hx
  · exact (h _ E.p ⟨x, hx⟩).mul (h _ E.q ⟨x, hx⟩)
  · exact continuous_const

theorem sum_confine (h : Q ⊆ Λ) (F d : Site → ℝ) :
    ∑ y ∈ Λ, F y * confine Q d y = ∑ y ∈ Q, F y * d y := by
  simp only [confine, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.inter_eq_right.mpr h]

theorem abs_freeVelocity_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (E : Axes N) (h : Q ⊆ Λ) (d : Site → ℝ)
    (x : Site) (σ : SpinConfiguration N) :
    |freeVelocity β s E Q d Λ x σ| ≤ ∑ y ∈ Q, |d y| := by
  have h0 : 0 ≤ ∑ y ∈ Q, |d y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold freeVelocity
  split_ifs with hx
  · rw [abs_mul, freeReading_own]
    refine (mul_le_of_le_one_right (abs_nonneg _)
      (plusBox_abs_le fun ω => (Frozen.sign_abs _).le)).trans
        ((abs_freeReading_le hβ hs (amplitude_mem (Local.axisP E) σ) _ _).trans_eq ?_)
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) ((sum_confine h (fun _ => 1)
      fun y => |d y|).trans (by simp only [one_mul]))
    rw [one_mul, confine, confine, apply_ite abs, abs_zero]
  · rwa [abs_zero]

/-- The velocities of the free regions are near the velocity of the infinite volume. -/
theorem near_velocity (hN : 2 ≤ N.val) (hν : IsSelectedState β e H ν) (hβ : 0 < β)
    (hl : IsApproach β e H ν l) (hp : 0 ≤ ⟪e.val, E.p⟫_ℝ) (heq : ⟪e.val, E.p⟫_ℝ = ⟪e.val, E.q⟫_ℝ)
    (hf : ⟪e.val, f.val⟫_ℝ = 0) (Q : Finset Site) (d : Site → ℝ) (x : Site) :
    Near l (fun p => freeLaw β e p.1 p.2) ν
      (fun p => freeVelocity β (along e p.1 E.p) E Q d p.2 x)
        (velocity β (along e H E.p) E Q d x) := by
  have hs : 0 ≤ along e H E.p := mul_nonneg hν.strength hp
  have hq (h : ℝ) : along e h E.q = along e h E.p := congrArg (h * ·) heq.symm
  have hm : Integrable (velocity β (along e H E.p) E Q d x) ν.toMeasure :=
    Integrable.of_bound (measurable_velocity hβ.le hs E Q d x).aestronglyMeasurable
      (∑ y ∈ Q, |d y|) (.of_forall (abs_velocity_le hβ.le hs E Q d x))
  have h1 := near_height (E := E) hν hβ hl (hp.trans_eq heq) x
  simp only [hq] at h1
  have h2 := Near.sum Q fun y _ => (near_kernel (u := Local.axisP E) hN hν hβ hl hp hf x
    y).mul_continuous (.const _ (d y))
  have h3 := h2.mul h1 zero_le_one (by
      filter_upwards [hl.contains {x}] with p hx σ
      rw [freeHeight, abs_mul, abs_of_nonneg (amplitude_nonneg _ σ x)]
      exact (mul_le_mul (amplitude_mem (Local.axisQ E) σ x).2
        (plusBox_abs_le fun ω => (Frozen.sign_abs _).le) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1)) fun σ => by
      rw [abs_of_nonneg (height_nonneg hβ.le hs (amplitude_nonneg _ σ) x)]
      exact height_le_one β _ (Local.axisQ E) σ x
  let a : C(SpinConfiguration N, ℝ) := ⟨fun σ => amplitude E.p σ x * amplitude E.q σ x,
    (continuous_amplitude_at E.p x).mul (continuous_amplitude_at E.q x)⟩
  refine .of_mul hl.law a (fun σ => mul_nonneg (amplitude_nonneg _ _ _) (amplitude_nonneg _ _ _))
    ?_ (Finset.sum_nonneg fun y _ => abs_nonneg (d y))
    (.of_forall fun p => integrable_spin (continuous_freeVelocity β _ E Q d p.2 x)) hm ?_
    (abs_velocity_le hβ.le hs E Q d x) (h3.congr ?_ ?_)
  · filter_upwards [Frozen.ae_amplitude_pos hβ.le hν.strength hν.gibbs (Local.axisP E),
      Frozen.ae_amplitude_pos hβ.le hν.strength hν.gibbs (Local.axisQ E)] with σ h4 h5
    exact mul_pos (h4 x) (h5 x)
  · filter_upwards [hl.positive, hl.contains Q] with p h4 h5
    exact abs_freeVelocity_le hβ.le (mul_nonneg h4.le hp) E h5 d x
  · filter_upwards [hl.contains {x}, hl.contains Q] with p h4 h5
    funext σ
    have hx : x ∈ p.2 := h4 (Finset.mem_singleton_self x)
    have h6 := mul_freeReading β (along e p.1 E.p) p.2 (confine Q d) (amplitude E.p σ) ⟨x, hx⟩
    rw [sum_confine h5] at h6
    have h7 := freeVelocity_in β (along e p.1 E.p) E Q d ⟨x, hx⟩ σ
    rw [freeReading_own] at h7
    change _ = amplitude E.p σ x * amplitude E.q σ x * _
    rw [h7, mul_mul_mul_comm, h6]
    rfl
  · funext σ
    change _ = amplitude E.p σ x * amplitude E.q σ x * velocity β (along e H E.p) E Q d x σ
    rw [velocity, mul_mul_mul_comm, mul_marked hβ.le hs (amplitude_nonneg _ σ)]
    rfl

end Free

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
